module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

/-!
# Metric Multigraphs: Combinatorial Skeleton, Point Carrier, Subsets, and Incidence

This module develops the combinatorial, algebraic, and set-theoretic foundations of metric
multigraphs admitting parallel bounded edges, self-loops, arbitrary vertex and edge cardinalities,
and unbounded half-lines (rays):
1. **Skeleton, combinatorial isomorphisms, point carrier, and binary `1`-chains**: `MetricGraph`,
   `MetricGraph.CombIso`, `MetricGraph.Point`, clamped parameterizations `MetricGraph.edgeMap` and
   `MetricGraph.rayMap`, `MetricGraph.edgeBoundary`, `MetricGraph.cycleSpace`, and
   `MetricGraph.CombIso.cycleSpaceEquiv`.
2. **Distinguished subsets, compact core, and piecewise assembly**: `MetricGraph.vertexSet`,
   `MetricGraph.openEdgeSet`, `MetricGraph.closedEdgeSet`, `MetricGraph.openRaySet`,
   `MetricGraph.closedRaySet`, `MetricGraph.compactCore`, `MetricGraph.mkFun`,
   `MetricGraph.edgeRestriction`, and `MetricGraph.rayRestriction`.
3. **Oriented incident half-edges and vertex degrees**: `MetricGraph.IncidHalfEdge`,
   `MetricGraph.incidHalfEdgeEquivSum`, `MetricGraph.enatVertexDegree`, `MetricGraph.vertexDegree`,
   and `MetricGraph.CombIso.incidHalfEdgeEquiv`.

## Main declarations

- `MetricGraph`, `MetricGraph.edgeLen`, `MetricGraph.ofEdgeLen`, `MetricGraph.CombIso`
- `MetricGraph.Point`, `MetricGraph.pointEquivSum`, `MetricGraph.edgeMidpoint`,
  `MetricGraph.edgeMap`, `MetricGraph.rayMap`
- `MetricGraph.chainSupport`, `MetricGraph.singleChain`, `MetricGraph.chainLength`,
  `MetricGraph.edgeBoundary`, `MetricGraph.cycleSpace`, `MetricGraph.CombIso.cycleSpaceEquiv`
- `MetricGraph.vertexSet`, `MetricGraph.openEdgeSet`, `MetricGraph.closedEdgeSet`,
  `MetricGraph.openRaySet`, `MetricGraph.closedRaySet`, `MetricGraph.compactCore`,
  `MetricGraph.mkFun`, `MetricGraph.edgeRestriction`, `MetricGraph.rayRestriction`
- `MetricGraph.IncidHalfEdge`, `MetricGraph.incidHalfEdgeEquivSum`,
  `MetricGraph.enatVertexDegree`, `MetricGraph.vertexDegree`,
  `MetricGraph.CombIso.incidHalfEdgeEquiv`

## References

* Martin Gugat, Jan Giesselmann, Teresa Kunkel, *On a nodal observer for a semilinear model for
  the flow in gas networks*, arXiv:2105.00184 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A metric multigraph on vertex index type `V`, directed bounded-edge index type `BEdge`, and
unbounded ray index type `Ray`, allowing parallel bounded edges and self-loops. -/
@[ext]
structure MetricGraph (V BEdge Ray : Type*) where
  /-- Source (initial) vertex $\mathrm{src}(e) \in V$ of bounded edge $e$. -/
  src : BEdge → V
  /-- Target (terminal) vertex $\mathrm{tgt}(e) \in V$ of bounded edge $e$. -/
  tgt : BEdge → V
  /-- Strictly positive length $\ell_e \in (0, +\infty)$ of bounded edge $e$. -/
  edgeLenPos : BEdge → Set.Ioi (0 : ℝ)
  /-- Attachment (origin) vertex $\mathrm{orig}(r) \in V$ of unbounded ray $r$. -/
  rayOrigin : Ray → V

namespace MetricGraph

section SkeletonAndIso
variable {V BEdge Ray : Type*}
section BasicGraph
variable (G : MetricGraph V BEdge Ray)
/-- Real length $\ell_e > 0$ of bounded edge $e$ in `G`. -/
def edgeLen (e : BEdge) : ℝ := (G.edgeLenPos e).val

/-- Definitional unfolding of `G.edgeLen e` as the underlying real of `G.edgeLenPos e`. -/
lemma edgeLen_def (e : BEdge) : G.edgeLen e = (G.edgeLenPos e).val := rfl

/-- Every bounded edge of `G` has strictly positive length $\ell_e > 0$. -/
theorem edgeLen_pos (e : BEdge) : 0 < G.edgeLen e := (G.edgeLenPos e).property

/-- Every bounded edge of `G` has nonnegative length. -/
lemma edgeLen_nonneg (e : BEdge) : 0 ≤ G.edgeLen e := (G.edgeLen_pos e).le

/-- Every bounded edge of `G` has nonzero length. -/
lemma edgeLen_ne_zero (e : BEdge) : G.edgeLen e ≠ 0 := (G.edgeLen_pos e).ne'
end BasicGraph

/-- Two metric multigraphs coincide iff they have identical `src`, `tgt`, `edgeLen`, and
`rayOrigin`. -/
theorem ext_iff_edgeLen {G₁ G₂ : MetricGraph V BEdge Ray} :
    G₁ = G₂ ↔ G₁.src = G₂.src ∧ G₁.tgt = G₂.tgt ∧
      G₁.edgeLen = G₂.edgeLen ∧ G₁.rayOrigin = G₂.rayOrigin := by
  rw [MetricGraph.ext_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp [funext_iff, Subtype.ext_iff, edgeLen]

section OfEdgeLen
variable (src tgt : BEdge → V) (edgeLen : BEdge → ℝ) (hLen : ∀ e, 0 < edgeLen e)
  (rayOrigin : Ray → V)
/-- Construct a `MetricGraph` from endpoint maps, positive real edge lengths, and ray origins. -/
def ofEdgeLen : MetricGraph V BEdge Ray := ⟨src, tgt, fun e ↦ ⟨edgeLen e, hLen e⟩, rayOrigin⟩

/-- Definitional unfolding of `ofEdgeLen`. -/
lemma ofEdgeLen_def :
    ofEdgeLen src tgt edgeLen hLen rayOrigin =
      ⟨src, tgt, fun e ↦ ⟨edgeLen e, hLen e⟩, rayOrigin⟩ := rfl

/-- Source-vertex map of a metric multigraph constructed via `ofEdgeLen`. -/
@[simp, grind =] lemma ofEdgeLen_src : (ofEdgeLen src tgt edgeLen hLen rayOrigin).src = src := rfl

/-- Target-vertex map of a metric multigraph constructed via `ofEdgeLen`. -/
@[simp, grind =] lemma ofEdgeLen_tgt : (ofEdgeLen src tgt edgeLen hLen rayOrigin).tgt = tgt := rfl

/-- Bounded-edge length of a metric multigraph constructed via `ofEdgeLen`. -/
@[simp, grind =] lemma ofEdgeLen_edgeLen (e : BEdge) :
    (ofEdgeLen src tgt edgeLen hLen rayOrigin).edgeLen e = edgeLen e := rfl

/-- Ray attachment map of a metric multigraph constructed via `ofEdgeLen`. -/
@[simp, grind =] lemma ofEdgeLen_rayOrigin :
    (ofEdgeLen src tgt edgeLen hLen rayOrigin).rayOrigin = rayOrigin := rfl
end OfEdgeLen

/-- Bundled combinatorial metric-graph isomorphism preserving bounded-edge lengths, unordered
bounded-edge endpoints (`Sym2`), and ray attachment vertices. -/
@[ext]
structure CombIso {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂) where
  /-- Bijection between vertex index types. -/
  vEquiv : V₁ ≃ V₂
  /-- Bijection between bounded-edge index types. -/
  bEdgeEquiv : BEdge₁ ≃ BEdge₂
  /-- Bijection between ray index types. -/
  rayEquiv : Ray₁ ≃ Ray₂
  /-- Preservation of bounded-edge lengths. -/
  edgeLen_eq : ∀ e, G₂.edgeLen (bEdgeEquiv e) = G₁.edgeLen e
  /-- Preservation of unordered bounded-edge endpoints in `Sym2 V₂`. -/
  endpoints_eq : ∀ e,
    s(G₂.src (bEdgeEquiv e), G₂.tgt (bEdgeEquiv e)) = s(vEquiv (G₁.src e), vEquiv (G₁.tgt e))
  /-- Preservation of ray attachment vertices. -/
  rayOrigin_eq : ∀ r, G₂.rayOrigin (rayEquiv r) = vEquiv (G₁.rayOrigin r)

section CombIsoAPI
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ V₃ BEdge₃ Ray₃ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
  {G₃ : MetricGraph V₃ BEdge₃ Ray₃}
/-- A combinatorial isomorphism preserves the length of every bounded edge. -/
@[simp, grind =] lemma CombIso.edgeLen_bEdgeEquiv (φ : G₁.CombIso G₂) (e : BEdge₁) :
    G₂.edgeLen (φ.bEdgeEquiv e) = G₁.edgeLen e := φ.edgeLen_eq e

/-- A combinatorial isomorphism intertwines ray origins with `φ.vEquiv`. -/
@[simp, grind =] lemma CombIso.rayOrigin_rayEquiv (φ : G₁.CombIso G₂) (r : Ray₁) :
    G₂.rayOrigin (φ.rayEquiv r) = φ.vEquiv (G₁.rayOrigin r) := φ.rayOrigin_eq r

/-- Each bounded edge under `φ` either preserves or reverses its directed endpoints. -/
theorem CombIso.endpoints_or (φ : G₁.CombIso G₂) (e : BEdge₁) :
    (G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
      G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e)) ∨
    (G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) ∧
      G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e)) := Sym2.eq_iff.mp (φ.endpoints_eq e)

/-- Combinatorial metric-graph isomorphisms preserve self-loops. -/
@[simp, grind =] theorem CombIso.src_eq_tgt_iff (φ : G₁.CombIso G₂) (e : BEdge₁) :
    G₂.src (φ.bEdgeEquiv e) = G₂.tgt (φ.bEdgeEquiv e) ↔ G₁.src e = G₁.tgt e := by
  rcases φ.endpoints_or e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht, φ.vEquiv.apply_eq_iff_eq]
  · rw [hs, ht, φ.vEquiv.apply_eq_iff_eq, eq_comm]

/-- Identity combinatorial metric-graph isomorphism on `G`. -/
def CombIso.refl (G : MetricGraph V BEdge Ray) : G.CombIso G :=
  ⟨Equiv.refl V, Equiv.refl BEdge, Equiv.refl Ray, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `CombIso.refl G`. -/
lemma CombIso.refl_def (G : MetricGraph V BEdge Ray) :
    CombIso.refl G =
      ⟨Equiv.refl V, Equiv.refl BEdge, Equiv.refl Ray, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Vertex bijection of `CombIso.refl G`. -/
@[simp, grind =] lemma CombIso.refl_vEquiv (G : MetricGraph V BEdge Ray) :
    (CombIso.refl G).vEquiv = Equiv.refl V := rfl

/-- Bounded-edge bijection of `CombIso.refl G`. -/
@[simp, grind =] lemma CombIso.refl_bEdgeEquiv (G : MetricGraph V BEdge Ray) :
    (CombIso.refl G).bEdgeEquiv = Equiv.refl BEdge := rfl

/-- Ray bijection of `CombIso.refl G`. -/
@[simp, grind =] lemma CombIso.refl_rayEquiv (G : MetricGraph V BEdge Ray) :
    (CombIso.refl G).rayEquiv = Equiv.refl Ray := rfl

/-- Inverse of a combinatorial metric-graph isomorphism. -/
def CombIso.symm (φ : G₁.CombIso G₂) : G₂.CombIso G₁ where
  vEquiv := φ.vEquiv.symm
  bEdgeEquiv := φ.bEdgeEquiv.symm
  rayEquiv := φ.rayEquiv.symm
  edgeLen_eq e₂ := by simpa using (φ.edgeLen_eq (φ.bEdgeEquiv.symm e₂)).symm
  endpoints_eq e₂ := by
    simpa using congrArg (Sym2.map φ.vEquiv.symm) (φ.endpoints_eq (φ.bEdgeEquiv.symm e₂)).symm
  rayOrigin_eq r₂ := φ.vEquiv.eq_symm_apply.mpr
    (by simpa using (φ.rayOrigin_eq (φ.rayEquiv.symm r₂)).symm)

/-- Component bijections of `φ.symm`. -/
lemma CombIso.symm_def (φ : G₁.CombIso G₂) :
    φ.symm.vEquiv = φ.vEquiv.symm ∧ φ.symm.bEdgeEquiv = φ.bEdgeEquiv.symm ∧
      φ.symm.rayEquiv = φ.rayEquiv.symm := ⟨rfl, rfl, rfl⟩

/-- Vertex bijection of `φ.symm`. -/
@[simp, grind =] lemma CombIso.symm_vEquiv (φ : G₁.CombIso G₂) :
    φ.symm.vEquiv = φ.vEquiv.symm := rfl

/-- Bounded-edge bijection of `φ.symm`. -/
@[simp, grind =] lemma CombIso.symm_bEdgeEquiv (φ : G₁.CombIso G₂) :
    φ.symm.bEdgeEquiv = φ.bEdgeEquiv.symm := rfl

/-- Ray bijection of `φ.symm`. -/
@[simp, grind =] lemma CombIso.symm_rayEquiv (φ : G₁.CombIso G₂) :
    φ.symm.rayEquiv = φ.rayEquiv.symm := rfl

/-- `CombIso.symm` is an involution. -/
@[simp, grind =] lemma CombIso.symm_symm (φ : G₁.CombIso G₂) : φ.symm.symm = φ := by ext <;> rfl

/-- The inverse of `CombIso.refl G` is `CombIso.refl G`. -/
@[simp, grind =] lemma CombIso.symm_refl (G : MetricGraph V BEdge Ray) :
    (CombIso.refl G).symm = CombIso.refl G := by ext <;> rfl

/-- Composition of two combinatorial metric-graph isomorphisms. -/
def CombIso.trans (φ : G₁.CombIso G₂) (ψ : G₂.CombIso G₃) : G₁.CombIso G₃ where
  vEquiv := φ.vEquiv.trans ψ.vEquiv
  bEdgeEquiv := φ.bEdgeEquiv.trans ψ.bEdgeEquiv
  rayEquiv := φ.rayEquiv.trans ψ.rayEquiv
  edgeLen_eq e := (ψ.edgeLen_eq _).trans (φ.edgeLen_eq e)
  endpoints_eq e := (ψ.endpoints_eq (φ.bEdgeEquiv e)).trans
    (by simpa using congrArg (Sym2.map ψ.vEquiv) (φ.endpoints_eq e))
  rayOrigin_eq _ := by simp

/-- Component bijections of `φ.trans ψ`. -/
lemma CombIso.trans_def (φ : G₁.CombIso G₂) (ψ : G₂.CombIso G₃) :
    (φ.trans ψ).vEquiv = φ.vEquiv.trans ψ.vEquiv ∧
      (φ.trans ψ).bEdgeEquiv = φ.bEdgeEquiv.trans ψ.bEdgeEquiv ∧
      (φ.trans ψ).rayEquiv = φ.rayEquiv.trans ψ.rayEquiv := ⟨rfl, rfl, rfl⟩

/-- Vertex bijection of `φ.trans ψ`. -/
@[simp, grind =] lemma CombIso.trans_vEquiv (φ : G₁.CombIso G₂) (ψ : G₂.CombIso G₃) :
    (φ.trans ψ).vEquiv = φ.vEquiv.trans ψ.vEquiv := rfl

/-- Bounded-edge bijection of `φ.trans ψ`. -/
@[simp, grind =] lemma CombIso.trans_bEdgeEquiv (φ : G₁.CombIso G₂) (ψ : G₂.CombIso G₃) :
    (φ.trans ψ).bEdgeEquiv = φ.bEdgeEquiv.trans ψ.bEdgeEquiv := rfl

/-- Ray bijection of `φ.trans ψ`. -/
@[simp, grind =] lemma CombIso.trans_rayEquiv (φ : G₁.CombIso G₂) (ψ : G₂.CombIso G₃) :
    (φ.trans ψ).rayEquiv = φ.rayEquiv.trans ψ.rayEquiv := rfl

/-- Left identity law for `CombIso.trans`. -/
@[simp] lemma CombIso.refl_trans (φ : G₁.CombIso G₂) : (CombIso.refl G₁).trans φ = φ := by
  ext <;> rfl

/-- Right identity law for `CombIso.trans`. -/
@[simp] lemma CombIso.trans_refl (φ : G₁.CombIso G₂) : φ.trans (CombIso.refl G₂) = φ := by
  ext <;> rfl
end CombIsoAPI
end SkeletonAndIso

section PointAndParameterizations
variable {V BEdge Ray : Type*}

/-- Canonical normal-form point carrier of `G`, consisting of vertices, interior bounded-edge
points $(e, t)$ with $t \in (0, \ell_e)$, and interior ray points $(r, t)$ with $t > 0$. -/
inductive Point (G : MetricGraph V BEdge Ray) : Type _
  /-- A vertex $v \in V$ viewed as a point of `G`. -/
  | vertex (v : V) : G.Point
  /-- An interior point at coordinate $t \in (0, \ell_e)$ along bounded edge $e$. -/
  | edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) : G.Point
  /-- An interior point at coordinate $t \in (0, +\infty)$ along unbounded ray $r$. -/
  | ray (r : Ray) (t : Set.Ioi (0 : ℝ)) : G.Point

/-- Coercion from a metric multigraph to its normal-form point carrier. -/
instance instCoeSortPoint : CoeSort (MetricGraph V BEdge Ray) (Type _) := ⟨MetricGraph.Point⟩
variable (G : MetricGraph V BEdge Ray)

/-- Canonical bijection between `G.Point` and the disjoint union
$V \sqcup (\bigsqcup_e (0, \ell_e)) \sqcup (Ray \times (0, +\infty))$. -/
def pointEquivSum :
    G.Point ≃ V ⊕ (Σ e : BEdge, Set.Ioo (0 : ℝ) (G.edgeLen e)) ⊕ (Ray × Set.Ioi (0 : ℝ)) where
  toFun | .vertex v => .inl v | .edge e t => .inr (.inl ⟨e, t⟩) | .ray r t => .inr (.inr ⟨r, t⟩)
  invFun | .inl v => .vertex v | .inr (.inl ⟨e, t⟩) => .edge e t | .inr (.inr ⟨r, t⟩) => .ray r t
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Definitional unfolding of `G.pointEquivSum` by point constructor. -/
lemma pointEquivSum_def (x : G.Point) :
    G.pointEquivSum x = match x with
      | .vertex v => .inl v | .edge e t => .inr (.inl ⟨e, t⟩) | .ray r t => .inr (.inr ⟨r, t⟩) := by
  cases x <;> rfl

/-- Evaluation of `G.pointEquivSum` on a vertex point. -/
@[simp, grind =] lemma pointEquivSum_vertex (v : V) : G.pointEquivSum (.vertex v) = .inl v := rfl

/-- Evaluation of `G.pointEquivSum` on an interior bounded-edge point. -/
@[simp, grind =] lemma pointEquivSum_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.pointEquivSum (.edge e t) = .inr (.inl ⟨e, t⟩) := rfl

/-- Evaluation of `G.pointEquivSum` on an interior ray point. -/
@[simp, grind =] lemma pointEquivSum_ray (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    G.pointEquivSum (.ray r t) = .inr (.inr ⟨r, t⟩) := rfl

/-- Evaluation of `G.pointEquivSum.symm` on the vertex summand. -/
@[simp, grind =] lemma pointEquivSum_symm_inl (v : V) :
    G.pointEquivSum.symm (.inl v) = .vertex v := rfl

/-- Evaluation of `G.pointEquivSum.symm` on the interior bounded-edge summand. -/
@[simp, grind =] lemma pointEquivSum_symm_inr_inl (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.pointEquivSum.symm (.inr (.inl ⟨e, t⟩)) = .edge e t := rfl

/-- Evaluation of `G.pointEquivSum.symm` on the interior ray summand. -/
@[simp, grind =] lemma pointEquivSum_symm_inr_inr (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    G.pointEquivSum.symm (.inr (.inr ⟨r, t⟩)) = .ray r t := rfl

/-- If `V` is nonempty, then `G.Point` is nonempty. -/
instance instNonemptyPoint [Nonempty V] : Nonempty G.Point := ⟨.vertex (Classical.arbitrary V)⟩

/-- `G.Point` is nonempty if and only if `V` is nonempty. -/
theorem nonempty_point_iff : Nonempty G.Point ↔ Nonempty V := by
  refine ⟨fun ⟨x⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  cases x with
  | vertex v => exact ⟨v⟩
  | edge e _ => exact ⟨G.src e⟩
  | ray r _ => exact ⟨G.rayOrigin r⟩

/-- Midpoint $(e, \ell_e / 2)$ of bounded edge $e$ in `G.Point`. -/
noncomputable def edgeMidpoint (e : BEdge) : G.Point :=
  .edge e ⟨G.edgeLen e / 2, by linarith [G.edgeLen_pos e], by linarith [G.edgeLen_pos e]⟩

/-- Definitional unfolding of `G.edgeMidpoint e`. -/
lemma edgeMidpoint_def (e : BEdge) :
    G.edgeMidpoint e =
      .edge e ⟨G.edgeLen e / 2, by linarith [G.edgeLen_pos e], by linarith [G.edgeLen_pos e]⟩ := rfl

/-- Clamped closed-edge parameterization $\iota_e : \mathbb{R} \to G.\mathrm{Point}$. -/
noncomputable def edgeMap (e : BEdge) (t : ℝ) : G.Point := by
  classical
  exact if ht0 : t ≤ 0 then .vertex (G.src e)
    else if htl : G.edgeLen e ≤ t then .vertex (G.tgt e)
    else .edge e ⟨t, not_le.mp ht0, not_le.mp htl⟩

/-- Piecewise unfolding of `G.edgeMap e t` by boundary and interior cases. -/
lemma edgeMap_def [DecidablePred (· ≤ (0 : ℝ))] (e : BEdge)
    [DecidablePred (G.edgeLen e ≤ ·)] (t : ℝ) :
    G.edgeMap e t =
      if ht0 : t ≤ 0 then .vertex (G.src e)
      else if htl : G.edgeLen e ≤ t then .vertex (G.tgt e)
      else .edge e ⟨t, not_le.mp ht0, not_le.mp htl⟩ := by
  simp only [edgeMap]; split_ifs <;> rfl

/-- For $t \le 0$, `edgeMap e t` evaluates to `.vertex (G.src e)`. -/
theorem edgeMap_of_le_zero (e : BEdge) {t : ℝ} (ht : t ≤ 0) :
    G.edgeMap e t = .vertex (G.src e) := by
  simp [edgeMap, ht]

/-- At coordinate `0`, `edgeMap e 0` evaluates to `.vertex (G.src e)`. -/
@[simp, grind =] theorem edgeMap_zero (e : BEdge) : G.edgeMap e 0 = .vertex (G.src e) :=
  G.edgeMap_of_le_zero e le_rfl

/-- For $\ell_e \le t$, `edgeMap e t` evaluates to `.vertex (G.tgt e)`. -/
theorem edgeMap_of_ge_edgeLen (e : BEdge) {t : ℝ} (ht : G.edgeLen e ≤ t) :
    G.edgeMap e t = .vertex (G.tgt e) := by
  simp [edgeMap, not_le_of_gt ((G.edgeLen_pos e).trans_le ht), ht]

/-- At coordinate `G.edgeLen e`, `edgeMap e (G.edgeLen e)` evaluates to `.vertex (G.tgt e)`. -/
@[simp, grind =] theorem edgeMap_edgeLen (e : BEdge) :
    G.edgeMap e (G.edgeLen e) = .vertex (G.tgt e) := G.edgeMap_of_ge_edgeLen e le_rfl

/-- On $(0, \ell_e)$, `edgeMap e t` evaluates to `.edge e ⟨t, ht⟩`. -/
theorem edgeMap_of_mem_Ioo (e : BEdge) {t : ℝ} (ht : t ∈ Set.Ioo 0 (G.edgeLen e)) :
    G.edgeMap e t = .edge e ⟨t, ht⟩ := by simp [edgeMap, not_le_of_gt ht.1, not_le_of_gt ht.2]

/-- Evaluation of `G.edgeMap e` at a subtype coordinate in $(0, \ell_e)$. -/
@[simp, grind =] lemma edgeMap_coe_Ioo (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.edgeMap e t.val = .edge e t := G.edgeMap_of_mem_Ioo e t.property

/-- Evaluation of `G.edgeMap e` at the midpoint coordinate $\ell_e / 2$. -/
@[simp, grind =] lemma edgeMap_half_edgeLen (e : BEdge) :
    G.edgeMap e (G.edgeLen e / 2) = G.edgeMidpoint e :=
  G.edgeMap_of_mem_Ioo e ⟨by linarith [G.edgeLen_pos e], by linarith [G.edgeLen_pos e]⟩

/-- Clamping `t` to $[0, \ell_e]$ leaves `G.edgeMap e t` unchanged. -/
lemma edgeMap_clamp (e : BEdge) (t : ℝ) :
    G.edgeMap e (max 0 (min (G.edgeLen e) t)) = G.edgeMap e t := by
  by_cases ht0 : t ≤ 0
  · rw [min_eq_right (ht0.trans (G.edgeLen_nonneg e)), max_eq_left ht0, G.edgeMap_zero,
      G.edgeMap_of_le_zero e ht0]
  · by_cases htl : G.edgeLen e ≤ t
    · rw [min_eq_left htl, max_eq_right (G.edgeLen_nonneg e), G.edgeMap_edgeLen,
        G.edgeMap_of_ge_edgeLen e htl]
    · rw [min_eq_right (le_of_not_ge htl), max_eq_right (le_of_not_ge ht0)]

/-- `G.edgeMap e` is injective on `[0, G.edgeLen e]` if and only if `G.src e ≠ G.tgt e`. -/
theorem injOn_edgeMap_Icc_iff (e : BEdge) :
    Set.InjOn (G.edgeMap e) (Set.Icc 0 (G.edgeLen e)) ↔ G.src e ≠ G.tgt e := by
  refine ⟨fun hinj hloop ↦ G.edgeLen_ne_zero e ?_, fun hne s hs t ht hst ↦ ?_⟩
  · exact (hinj ⟨le_rfl, G.edgeLen_nonneg e⟩ ⟨G.edgeLen_nonneg e, le_rfl⟩
      (by rw [G.edgeMap_zero, G.edgeMap_edgeLen, hloop])).symm
  · have htri : ∀ {u : ℝ}, u ∈ Set.Icc 0 (G.edgeLen e) →
        u = 0 ∨ u = G.edgeLen e ∨ u ∈ Set.Ioo 0 (G.edgeLen e) := fun hu ↦
      (eq_or_lt_of_le hu.1).imp Eq.symm fun h1 ↦
        (eq_or_lt_of_le hu.2).imp id fun h2 ↦ ⟨h1, h2⟩
    rcases htri hs with rfl | rfl | hs' <;> rcases htri ht with rfl | rfl | ht'
    · rfl
    · rw [G.edgeMap_zero, G.edgeMap_edgeLen] at hst; exact absurd (Point.vertex.inj hst) hne
    · rw [G.edgeMap_zero, G.edgeMap_of_mem_Ioo e ht'] at hst; cases hst
    · rw [G.edgeMap_edgeLen, G.edgeMap_zero] at hst; exact absurd (Point.vertex.inj hst).symm hne
    · rfl
    · rw [G.edgeMap_edgeLen, G.edgeMap_of_mem_Ioo e ht'] at hst; cases hst
    · rw [G.edgeMap_of_mem_Ioo e hs', G.edgeMap_zero] at hst; cases hst
    · rw [G.edgeMap_of_mem_Ioo e hs', G.edgeMap_edgeLen] at hst; cases hst
    · rw [G.edgeMap_of_mem_Ioo e hs', G.edgeMap_of_mem_Ioo e ht'] at hst
      injection hst with _ hval; exact Subtype.mk.inj hval

/-- Clamped closed-ray parameterization $\iota_r : \mathbb{R} \to G.\mathrm{Point}$. -/
noncomputable def rayMap (r : Ray) (t : ℝ) : G.Point := by
  classical
  exact if ht : t ≤ 0 then .vertex (G.rayOrigin r) else .ray r ⟨t, not_le.mp ht⟩

/-- Piecewise unfolding of `G.rayMap r t` across $(-\infty, 0]$ and $(0, +\infty)$. -/
lemma rayMap_def [DecidablePred (· ≤ (0 : ℝ))] (r : Ray) (t : ℝ) :
    G.rayMap r t = if ht : t ≤ 0 then .vertex (G.rayOrigin r) else .ray r ⟨t, not_le.mp ht⟩ := by
  simp only [rayMap]; split_ifs <;> rfl

/-- For $t \le 0$, `rayMap r t` evaluates to `.vertex (G.rayOrigin r)`. -/
theorem rayMap_of_le_zero (r : Ray) {t : ℝ} (ht : t ≤ 0) :
    G.rayMap r t = .vertex (G.rayOrigin r) := by simp [rayMap, ht]

/-- At coordinate `0`, `rayMap r 0` evaluates to `.vertex (G.rayOrigin r)`. -/
@[simp, grind =] theorem rayMap_zero (r : Ray) : G.rayMap r 0 = .vertex (G.rayOrigin r) :=
  G.rayMap_of_le_zero r le_rfl

/-- For $t > 0$, `rayMap r t` evaluates to `.ray r ⟨t, ht⟩`. -/
theorem rayMap_of_pos (r : Ray) {t : ℝ} (ht : 0 < t) : G.rayMap r t = .ray r ⟨t, ht⟩ := by
  simp [rayMap, not_le_of_gt ht]

/-- Evaluation of `G.rayMap r` at a subtype coordinate in $(0, +\infty)$. -/
@[simp, grind =] lemma rayMap_coe_Ioi (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    G.rayMap r t.val = .ray r t := G.rayMap_of_pos r t.property

/-- Clamping `t` below at `0` leaves `G.rayMap r t` unchanged. -/
lemma rayMap_max_zero (r : Ray) (t : ℝ) : G.rayMap r (max 0 t) = G.rayMap r t := by
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht, G.rayMap_zero, G.rayMap_of_le_zero r ht]
  · rw [max_eq_right (le_of_not_ge ht)]

/-- Every ray parameterization `G.rayMap r` is injective on `[0, +∞)`. -/
theorem injOn_rayMap_Ici (r : Ray) : Set.InjOn (G.rayMap r) (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs0 <;>
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht0
  · rfl
  · rw [G.rayMap_zero, G.rayMap_of_pos r ht0] at hst; cases hst
  · rw [G.rayMap_of_pos r hs0, G.rayMap_zero] at hst; cases hst
  · rw [G.rayMap_of_pos r hs0, G.rayMap_of_pos r ht0] at hst
    injection hst with _ hval; exact Subtype.mk.inj hval
end PointAndParameterizations

section BinaryChainsAndCycleSpace
variable {V BEdge Ray : Type*}
/-- Finite support $\{e \in \mathcal{E}_{\mathrm{b}} \mid c(e) \ne 0\}$ of a binary `1`-chain. -/
noncomputable def chainSupport [Fintype BEdge] (c : BEdge → ZMod 2) : Finset BEdge :=
  Finset.univ.filter fun e ↦ c e ≠ 0

/-- Definitional unfolding of `chainSupport c` as a filtered `Finset.univ`. -/
lemma chainSupport_def [Fintype BEdge] (c : BEdge → ZMod 2) :
    chainSupport c = Finset.univ.filter (fun e ↦ c e ≠ 0) := rfl

/-- An edge lies in `chainSupport c` if and only if `c e ≠ 0`. -/
@[simp, grind =] lemma mem_chainSupport_iff [Fintype BEdge] {c : BEdge → ZMod 2} {e : BEdge} :
    e ∈ chainSupport c ↔ c e ≠ 0 := by simp [chainSupport]

/-- The zero `1`-chain has empty support. -/
@[simp, grind =] lemma chainSupport_zero [Fintype BEdge] :
    chainSupport (0 : BEdge → ZMod 2) = ∅ := by ext e; simp

/-- A binary `1`-chain has empty support if and only if it is zero. -/
lemma chainSupport_eq_empty_iff [Fintype BEdge] (c : BEdge → ZMod 2) :
    chainSupport c = ∅ ↔ c = 0 := by rw [Finset.eq_empty_iff_forall_notMem, funext_iff]; simp

/-- The support of a sum of binary `1`-chains is contained in the union of their supports. -/
lemma chainSupport_add_subset [Fintype BEdge] [DecidableEq BEdge] (c₁ c₂ : BEdge → ZMod 2) :
    chainSupport (c₁ + c₂) ⊆ chainSupport c₁ ∪ chainSupport c₂ := by
  intro e he; rw [Finset.mem_union]; rw [mem_chainSupport_iff, Pi.add_apply] at he
  by_contra h; rw [not_or, mem_chainSupport_iff, mem_chainSupport_iff, not_not, not_not] at h
  exact he (by rw [h.1, h.2, add_zero])

/-- Elementary indicator `1`-chain $\mathbf{1}_e$ supported at bounded edge `e`. -/
noncomputable def singleChain (e : BEdge) : BEdge → ZMod 2 := by classical exact Pi.single e 1

/-- Characterization of `singleChain e` as `Pi.single e 1`. -/
lemma singleChain_def [DecidableEq BEdge] (e : BEdge) : singleChain e = Pi.single e 1 := by
  ext e'; by_cases h : e' = e <;> simp [singleChain, h]

/-- `singleChain e` evaluates to `1` at `e`. -/
@[simp, grind =] lemma singleChain_self (e : BEdge) : singleChain e e = 1 := by
  classical simp [singleChain]

/-- `singleChain e` vanishes at any edge `e' ≠ e`. -/
@[simp, grind =] lemma singleChain_of_ne {e e' : BEdge} (h : e' ≠ e) : singleChain e e' = 0 := by
  classical simp [singleChain, h]

/-- The support of `singleChain e` is the singleton `{e}`. -/
@[simp, grind =] lemma chainSupport_singleChain [Fintype BEdge] (e : BEdge) :
    chainSupport (singleChain e) = {e} := by ext e'; by_cases h : e' = e <;> simp [h]

section GraphChains
variable [Fintype BEdge] (G : MetricGraph V BEdge Ray)
/-- Metric length $\ell(c) = \sum_{e \in \mathrm{supp}(c)} \ell_e$ of a binary `1`-chain `c`. -/
noncomputable def chainLength (c : BEdge → ZMod 2) : ℝ := ∑ e ∈ chainSupport c, G.edgeLen e

/-- Definitional unfolding of `G.chainLength c`. -/
lemma chainLength_def (c : BEdge → ZMod 2) : G.chainLength c = ∑ e ∈ chainSupport c, G.edgeLen e :=
  rfl

/-- The zero `1`-chain has length `0`. -/
@[simp, grind =] lemma chainLength_zero : G.chainLength 0 = 0 := by simp [chainLength]

/-- Every binary `1`-chain has nonnegative length. -/
lemma chainLength_nonneg (c : BEdge → ZMod 2) : 0 ≤ G.chainLength c :=
  Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e

/-- Every nonzero binary `1`-chain has strictly positive length. -/
lemma chainLength_pos_of_ne_zero {c : BEdge → ZMod 2} (hc : c ≠ 0) : 0 < G.chainLength c :=
  Finset.sum_pos (fun e _ ↦ G.edgeLen_pos e)
    (Finset.ne_empty_iff_nonempty.mp (mt (chainSupport_eq_empty_iff c).mp hc))

/-- The length of `singleChain e` equals `G.edgeLen e`. -/
@[simp, grind =] lemma chainLength_singleChain (e : BEdge) :
    G.chainLength (singleChain e) = G.edgeLen e := by
  rw [chainLength_def, chainSupport_singleChain, Finset.sum_singleton]

/-- Subadditivity of `G.chainLength` under modulo-`2` chain addition. -/
lemma chainLength_add_le (c₁ c₂ : BEdge → ZMod 2) :
    G.chainLength (c₁ + c₂) ≤ G.chainLength c₁ + G.chainLength c₂ := by
  classical
  rw [chainLength_def, chainLength_def, chainLength_def]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (chainSupport_add_subset c₁ c₂)
    fun e _ _ ↦ G.edgeLen_nonneg e).trans ?_
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e)

/-- $\mathbb{F}_2$-linear incidence boundary operator
$\partial_1 : \mathbb{F}_2^{\mathcal{E}_{\mathrm{b}}} \to \mathbb{F}_2^{(\mathcal{V})}$. -/
noncomputable def edgeBoundary : (BEdge → ZMod 2) →ₗ[ZMod 2] (V →₀ ZMod 2) where
  toFun c := ∑ e : BEdge, c e • (Finsupp.single (G.src e) 1 + Finsupp.single (G.tgt e) 1)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional unfolding of `G.edgeBoundary c`. -/
lemma edgeBoundary_def (c : BEdge → ZMod 2) :
    G.edgeBoundary c =
      ∑ e : BEdge, c e • (Finsupp.single (G.src e) 1 + Finsupp.single (G.tgt e) 1) := rfl

/-- Vertexwise evaluation of `G.edgeBoundary c` at `v`. -/
lemma edgeBoundary_apply [DecidableEq V] (c : BEdge → ZMod 2) (v : V) :
    G.edgeBoundary c v =
      ∑ e : BEdge, ((if G.src e = v then c e else 0) + (if G.tgt e = v then c e else 0)) := by
  rw [edgeBoundary_def, sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finsupp.single_apply, mul_add, mul_ite, mul_one, mul_zero, eq_comm (a := v)]

/-- Action of `G.edgeBoundary` on the elementary indicator `1`-chain `singleChain e`. -/
@[simp, grind =] lemma edgeBoundary_singleChain (e : BEdge) :
    G.edgeBoundary (singleChain e) = Finsupp.single (G.src e) 1 + Finsupp.single (G.tgt e) 1 := by
  classical
  rw [edgeBoundary_def]
  have h : ∀ x : BEdge, singleChain e x •
      (Finsupp.single (G.src x) (1 : ZMod 2) + Finsupp.single (G.tgt x) 1) =
      if x = e then Finsupp.single (G.src e) 1 + Finsupp.single (G.tgt e) 1 else 0 :=
    fun x ↦ by by_cases hx : x = e <;> simp [hx]
  simp [h]

/-- On any self-loop `e` (`G.src e = G.tgt e`), `G.edgeBoundary (singleChain e) = 0`. -/
theorem edgeBoundary_singleChain_of_loop {e : BEdge} (h : G.src e = G.tgt e) :
    G.edgeBoundary (singleChain e) = 0 := by
  rw [G.edgeBoundary_singleChain, h]; ext v
  by_cases hv : G.tgt e = v <;> simp [hv, CharTwo.add_self_eq_zero]

/-- Binary cycle space $Z_1(\mathcal{G}; \mathbb{F}_2) := \ker \partial_1$. -/
noncomputable def cycleSpace : Submodule (ZMod 2) (BEdge → ZMod 2) := LinearMap.ker G.edgeBoundary

/-- Definitional unfolding of `G.cycleSpace` as `LinearMap.ker G.edgeBoundary`. -/
lemma cycleSpace_def : G.cycleSpace = LinearMap.ker G.edgeBoundary := rfl

/-- A binary `1`-chain lies in `G.cycleSpace` if and only if its boundary vanishes. -/
@[simp, grind =] lemma mem_cycleSpace_iff (c : BEdge → ZMod 2) :
    c ∈ G.cycleSpace ↔ G.edgeBoundary c = 0 := Iff.rfl
end GraphChains

section CycleSpaceIso
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂} (φ : G₁.CombIso G₂)

/-- Pushforward of binary cycles across `φ : G₁.CombIso G₂`. -/
theorem CombIso.comp_bEdgeEquiv_symm_mem_cycleSpace (c₁ : G₁.cycleSpace) :
    c₁.val ∘ φ.bEdgeEquiv.symm ∈ G₂.cycleSpace := by
  classical
  rw [G₂.mem_cycleSpace_iff]; ext v₂
  rw [G₂.edgeBoundary_apply, ← Equiv.sum_comp φ.bEdgeEquiv]
  have hsum : ∑ e₁ : BEdge₁,
      ((if G₂.src (φ.bEdgeEquiv e₁) =
        v₂ then (c₁.val ∘ φ.bEdgeEquiv.symm) (φ.bEdgeEquiv e₁) else 0) +
       (if G₂.tgt (φ.bEdgeEquiv e₁) = v₂ then (c₁.val ∘ φ.bEdgeEquiv.symm) (φ.bEdgeEquiv e₁)
        else 0)) = G₁.edgeBoundary c₁.val (φ.vEquiv.symm v₂) := by
    rw [G₁.edgeBoundary_apply]; refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases φ.endpoints_or e₁ with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simp only [hs, ht, Equiv.eq_symm_apply]
    · simp only [hs, ht, Equiv.eq_symm_apply, add_comm]
  rw [hsum, DFunLike.congr_fun ((G₁.mem_cycleSpace_iff c₁.val).mp c₁.property) _]; rfl

/-- Canonical length-preserving $\mathbb{F}_2$-linear isomorphism between binary cycle spaces. -/
noncomputable def CombIso.cycleSpaceEquiv : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace where
  toFun c₁ := ⟨c₁.val ∘ φ.bEdgeEquiv.symm, φ.comp_bEdgeEquiv_symm_mem_cycleSpace c₁⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun c₂ := ⟨c₂.val ∘ φ.bEdgeEquiv, by simpa using φ.symm.comp_bEdgeEquiv_symm_mem_cycleSpace c₂⟩
  left_inv c₁ := by ext e₁; simp
  right_inv c₂ := by ext e₂; simp

/-- Underlying binary `1`-chain of `φ.cycleSpaceEquiv c₁`. -/
lemma CombIso.cycleSpaceEquiv_def (c₁ : G₁.cycleSpace) :
    (φ.cycleSpaceEquiv c₁).val = c₁.val ∘ φ.bEdgeEquiv.symm := rfl

/-- Edgewise evaluation of `φ.cycleSpaceEquiv c₁`. -/
@[simp, grind =] lemma CombIso.coe_cycleSpaceEquiv_apply (c₁ : G₁.cycleSpace) (e₂ : BEdge₂) :
    (φ.cycleSpaceEquiv c₁ : BEdge₂ → ZMod 2) e₂ = c₁.val (φ.bEdgeEquiv.symm e₂) := rfl

/-- Edgewise evaluation of `φ.cycleSpaceEquiv.symm c₂`. -/
@[simp, grind =] lemma CombIso.coe_cycleSpaceEquiv_symm_apply (c₂ : G₂.cycleSpace) (e₁ : BEdge₁) :
    (φ.cycleSpaceEquiv.symm c₂ : BEdge₁ → ZMod 2) e₁ = c₂.val (φ.bEdgeEquiv e₁) := rfl

/-- `CombIso.cycleSpaceEquiv` preserves `chainLength` on every cycle. -/
@[simp, grind =] theorem CombIso.chainLength_cycleSpaceEquiv (c₁ : G₁.cycleSpace) :
    G₂.chainLength (φ.cycleSpaceEquiv c₁).val = G₁.chainLength c₁.val := by
  rw [chainLength_def, chainSupport_def, Finset.sum_filter, chainLength_def, chainSupport_def,
    Finset.sum_filter, ← Equiv.sum_comp φ.bEdgeEquiv]
  exact Finset.sum_congr rfl fun e₁ _ ↦ by simp [φ.edgeLen_eq e₁]
end CycleSpaceIso
end BinaryChainsAndCycleSpace

section SubsetsAndPiecewise
variable {V BEdge Ray α : Type*} (G : MetricGraph V BEdge Ray)
/-- Set of vertex points $\mathcal{G}_{\mathcal{V}} \subseteq G.\mathrm{Point}$. -/
def vertexSet : Set G.Point := Set.range Point.vertex

/-- Definitional unfolding of `G.vertexSet` as `Set.range Point.vertex`. -/
lemma vertexSet_def : G.vertexSet = Set.range Point.vertex := rfl

/-- Membership characterization for `G.vertexSet`. -/
@[simp, grind =] lemma mem_vertexSet_iff {x : G.Point} : x ∈ G.vertexSet ↔ ∃ v : V, .vertex v = x :=
  Iff.rfl

/-- Every vertex point `.vertex v` lies in `G.vertexSet`. -/
lemma vertex_mem_vertexSet (v : V) : .vertex v ∈ G.vertexSet := ⟨v, rfl⟩

/-- Open bounded-edge interior $\mathring{e} = \{(e, t) : t \in (0, \ell_e)\}$. -/
def openEdgeSet (e : BEdge) : Set G.Point := Set.range (Point.edge e)

/-- Definitional unfolding of `G.openEdgeSet e` as `Set.range (Point.edge e)`. -/
lemma openEdgeSet_def (e : BEdge) : G.openEdgeSet e = Set.range (Point.edge e) := rfl

/-- Membership characterization for `G.openEdgeSet e`. -/
@[simp, grind =] lemma mem_openEdgeSet_iff (e : BEdge) {x : G.Point} :
    x ∈ G.openEdgeSet e ↔ ∃ t : Set.Ioo (0 : ℝ) (G.edgeLen e), .edge e t = x := Iff.rfl

/-- Every interior point `.edge e t` lies in `G.openEdgeSet e`. -/
lemma edge_mem_openEdgeSet (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    .edge e t ∈ G.openEdgeSet e := ⟨t, rfl⟩

/-- Closed bounded-edge subset $\bar{e} = \iota_e([0, \ell_e])$. -/
noncomputable def closedEdgeSet (e : BEdge) : Set G.Point := G.edgeMap e '' Set.Icc 0 (G.edgeLen e)

/-- Definitional unfolding of `G.closedEdgeSet e`. -/
lemma closedEdgeSet_def (e : BEdge) : G.closedEdgeSet e = G.edgeMap e '' Set.Icc 0 (G.edgeLen e) :=
  rfl

/-- Membership characterization for `G.closedEdgeSet e`. -/
@[simp, grind =] lemma mem_closedEdgeSet_iff (e : BEdge) {x : G.Point} :
    x ∈ G.closedEdgeSet e ↔ ∃ t ∈ Set.Icc 0 (G.edgeLen e), G.edgeMap e t = x := Iff.rfl

/-- Open ray interior $\mathring{r} = \{(r, t) : t > 0\}$. -/
def openRaySet (r : Ray) : Set G.Point := Set.range (Point.ray r)

/-- Definitional unfolding of `G.openRaySet r` as `Set.range (Point.ray r)`. -/
lemma openRaySet_def (r : Ray) : G.openRaySet r = Set.range (Point.ray r) := rfl

/-- Membership characterization for `G.openRaySet r`. -/
@[simp, grind =] lemma mem_openRaySet_iff (r : Ray) {x : G.Point} :
    x ∈ G.openRaySet r ↔ ∃ t : Set.Ioi (0 : ℝ), .ray r t = x := Iff.rfl

/-- Every interior ray point `.ray r t` lies in `G.openRaySet r`. -/
lemma ray_mem_openRaySet (r : Ray) (t : Set.Ioi (0 : ℝ)) : .ray r t ∈ G.openRaySet r :=
  ⟨t, rfl⟩

/-- Closed ray subset $\bar{r} = \iota_r([0, +\infty))$. -/
noncomputable def closedRaySet (r : Ray) : Set G.Point := G.rayMap r '' Set.Ici 0

/-- Definitional unfolding of `G.closedRaySet r`. -/
lemma closedRaySet_def (r : Ray) : G.closedRaySet r = G.rayMap r '' Set.Ici 0 := rfl

/-- Membership characterization for `G.closedRaySet r`. -/
@[simp, grind =] lemma mem_closedRaySet_iff (r : Ray) {x : G.Point} :
    x ∈ G.closedRaySet r ↔ ∃ t ≥ 0, G.rayMap r t = x := Iff.rfl

/-- Compact core $\mathcal{K} = \bigcup_{e \in \mathcal{E}_{\mathrm{b}}} \bar{e}$ of `G`. -/
noncomputable def compactCore : Set G.Point := ⋃ e : BEdge, G.closedEdgeSet e

/-- Definitional unfolding of `G.compactCore` as the union of closed bounded edges. -/
lemma compactCore_def : G.compactCore = ⋃ e : BEdge, G.closedEdgeSet e := rfl

/-- Membership characterization for `G.compactCore`. -/
@[simp, grind =] lemma mem_compactCore_iff {x : G.Point} :
    x ∈ G.compactCore ↔ ∃ e : BEdge, x ∈ G.closedEdgeSet e := Set.mem_iUnion

/-- Decomposition $\bar{e} = \{\mathrm{src}(e), \mathrm{tgt}(e)\} \cup \mathring{e}$. -/
theorem closedEdgeSet_eq_insert_union (e : BEdge) :
    G.closedEdgeSet e = {.vertex (G.src e), .vertex (G.tgt e)} ∪ G.openEdgeSet e := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [G.edgeMap_zero]; exact Or.inl (Or.inl rfl)
    · rcases eq_or_lt_of_le ht.2 with rfl | htl
      · rw [G.edgeMap_edgeLen]; exact Or.inl (Or.inr rfl)
      · rw [G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩]; exact Or.inr ⟨⟨t, ht0, htl⟩, rfl⟩
  · rintro ((rfl | rfl) | ⟨t, rfl⟩)
    · exact ⟨0, ⟨le_rfl, G.edgeLen_nonneg e⟩, G.edgeMap_zero e⟩
    · exact ⟨G.edgeLen e, ⟨G.edgeLen_nonneg e, le_rfl⟩, G.edgeMap_edgeLen e⟩
    · exact ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, G.edgeMap_coe_Ioo e t⟩

/-- Every open bounded edge is contained in the corresponding closed bounded edge. -/
lemma openEdgeSet_subset_closedEdgeSet (e : BEdge) : G.openEdgeSet e ⊆ G.closedEdgeSet e := by
  rw [G.closedEdgeSet_eq_insert_union e]; exact Set.subset_union_right

/-- The midpoint of every bounded edge belongs to `G.compactCore`. -/
theorem edgeMidpoint_mem_compactCore (e : BEdge) : G.edgeMidpoint e ∈ G.compactCore :=
  Set.mem_iUnion.mpr ⟨e, G.openEdgeSet_subset_closedEdgeSet e ⟨_, rfl⟩⟩

/-- Decomposition $\bar{r} = \{\mathrm{orig}(r)\} \cup \mathring{r}$ of a closed ray. -/
theorem closedRaySet_eq_insert_union (r : Ray) :
    G.closedRaySet r = insert (.vertex (G.rayOrigin r)) (G.openRaySet r) := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · rw [G.rayMap_zero]; exact Or.inl rfl
    · rw [G.rayMap_of_pos r ht0]; exact Or.inr ⟨⟨t, ht0⟩, rfl⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨0, le_rfl, G.rayMap_zero r⟩
    · exact ⟨t.val, t.property.le, G.rayMap_coe_Ioi r t⟩

/-- Every open ray is contained in the corresponding closed ray. -/
lemma openRaySet_subset_closedRaySet (r : Ray) : G.openRaySet r ⊆ G.closedRaySet r := by
  rw [G.closedRaySet_eq_insert_union r]; exact Set.subset_insert _ _

/-- `G.Point` is partitioned into `G.vertexSet`, all open bounded edges, and all open rays. -/
theorem univ_eq_vertexSet_union :
    (Set.univ : Set G.Point) =
      G.vertexSet ∪ (⋃ e : BEdge, G.openEdgeSet e) ∪ (⋃ r : Ray, G.openRaySet r) := by
  ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, true_iff]
  cases x with
  | vertex v => exact Or.inl (Or.inl ⟨v, rfl⟩)
  | edge e t => exact Or.inl (Or.inr ⟨e, t, rfl⟩)
  | ray r t => exact Or.inr ⟨r, t, rfl⟩

/-- `G.vertexSet` is disjoint from every open bounded edge. -/
theorem disjoint_vertexSet_openEdgeSet (e : BEdge) : Disjoint G.vertexSet (G.openEdgeSet e) := by
  rw [Set.disjoint_iff]; rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; cases h

/-- `G.vertexSet` is disjoint from every open ray. -/
theorem disjoint_vertexSet_openRaySet (r : Ray) : Disjoint G.vertexSet (G.openRaySet r) := by
  rw [Set.disjoint_iff]; rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; cases h

/-- Every open bounded edge is disjoint from every open ray. -/
theorem disjoint_openEdgeSet_openRaySet (e : BEdge) (r : Ray) :
    Disjoint (G.openEdgeSet e) (G.openRaySet r) := by
  rw [Set.disjoint_iff]; rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; cases h

/-- Distinct bounded edges have disjoint open interiors. -/
theorem disjoint_openEdgeSet {e₁ e₂ : BEdge} (hne : e₁ ≠ e₂) :
    Disjoint (G.openEdgeSet e₁) (G.openEdgeSet e₂) := by
  rw [Set.disjoint_iff]; rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; injection h with he _; exact hne he.symm

/-- Distinct unbounded rays have disjoint open interiors. -/
theorem disjoint_openRaySet {r₁ r₂ : Ray} (hne : r₁ ≠ r₂) :
    Disjoint (G.openRaySet r₁) (G.openRaySet r₂) := by
  rw [Set.disjoint_iff]; rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; injection h with hr _; exact hne hr.symm

section MkFunAPI
variable (uV : V → α) (uE : BEdge → ℝ → α) (uR : Ray → ℝ → α)
/-- Piecewise function assembly on `G.Point` from vertex, bounded-edge, and ray profiles. -/
def mkFun : G.Point → α
  | .vertex v => uV v
  | .edge e t => uE e t.val
  | .ray r t => uR r t.val

/-- Definitional unfolding of `G.mkFun uV uE uR` by point constructor. -/
lemma mkFun_def (x : G.Point) :
    G.mkFun uV uE uR x =
      match x with | .vertex v => uV v | .edge e t => uE e t.val | .ray r t => uR r t.val := by
  cases x <;> rfl

/-- Evaluation of `G.mkFun` at a vertex point. -/
@[simp, grind =] lemma mkFun_vertex (v : V) : G.mkFun uV uE uR (.vertex v) = uV v := rfl

/-- Evaluation of `G.mkFun` at an interior bounded-edge point. -/
@[simp, grind =] lemma mkFun_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.mkFun uV uE uR (.edge e t) = uE e t.val := rfl

/-- Evaluation of `G.mkFun` at an interior ray point. -/
@[simp, grind =] lemma mkFun_ray (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    G.mkFun uV uE uR (.ray r t) = uR r t.val := rfl

/-- Endpoint-compatible bounded-edge evaluation of `G.mkFun`. -/
theorem mkFun_edgeMap (e : BEdge) (h0 : uE e 0 = uV (G.src e))
    (hl : uE e (G.edgeLen e) = uV (G.tgt e)) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    G.mkFun uV uE uR (G.edgeMap e t) = uE e t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [G.edgeMap_zero, mkFun_vertex, h0]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [G.edgeMap_edgeLen, mkFun_vertex, hl]
    · rw [G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩, mkFun_edge]

/-- Origin-compatible ray evaluation of `G.mkFun`. -/
theorem mkFun_rayMap (r : Ray) (h0 : uR r 0 = uV (G.rayOrigin r)) {t : ℝ} (ht : 0 ≤ t) :
    G.mkFun uV uE uR (G.rayMap r t) = uR r t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [G.rayMap_zero, mkFun_vertex, h0]
  · rw [G.rayMap_of_pos r ht0, mkFun_ray]
end MkFunAPI

/-- Edge restriction $u|_e = u \circ \iota_e : [0, \ell_e] \to \alpha$ of `u : G.Point → α`. -/
noncomputable def edgeRestriction (u : G.Point → α) (e : BEdge)
    (t : Set.Icc (0 : ℝ) (G.edgeLen e)) : α := u (G.edgeMap e t.val)

/-- Definitional unfolding of `G.edgeRestriction u e` as a function on `[0, G.edgeLen e]`. -/
lemma edgeRestriction_def (u : G.Point → α) (e : BEdge) :
    G.edgeRestriction u e = fun t ↦ u (G.edgeMap e t.val) := rfl

/-- Pointwise evaluation of `G.edgeRestriction u e`. -/
@[simp, grind =] lemma edgeRestriction_apply (u : G.Point → α) (e : BEdge)
    (t : Set.Icc (0 : ℝ) (G.edgeLen e)) : G.edgeRestriction u e t = u (G.edgeMap e t.val) := rfl

/-- Ray restriction $u|_r = u \circ \iota_r : [0, +\infty) \to \alpha$ of `u : G.Point → α`. -/
noncomputable def rayRestriction (u : G.Point → α) (r : Ray) (t : Set.Ici (0 : ℝ)) : α :=
  u (G.rayMap r t.val)

/-- Definitional unfolding of `G.rayRestriction u r` as a function on `[0, +∞)`. -/
lemma rayRestriction_def (u : G.Point → α) (r : Ray) :
    G.rayRestriction u r = fun t ↦ u (G.rayMap r t.val) := rfl

/-- Pointwise evaluation of `G.rayRestriction u r`. -/
@[simp, grind =] lemma rayRestriction_apply (u : G.Point → α) (r : Ray) (t : Set.Ici (0 : ℝ)) :
    G.rayRestriction u r t = u (G.rayMap r t.val) := rfl
end SubsetsAndPiecewise

section IncidenceAndDegree
variable {V BEdge Ray : Type*}
section BasicDegree
/-- Oriented half-edges incident to vertex `v` in `G`, counting each self-loop twice (`outEdge` and
`inEdge`). -/
inductive IncidHalfEdge (G : MetricGraph V BEdge Ray) (v : V) : Type _
  /-- Outgoing bounded half-edge at coordinate $0$ when $\mathrm{src}(e) = v$. -/
  | outEdge (e : BEdge) (h : G.src e = v) : G.IncidHalfEdge v
  /-- Incoming bounded half-edge at coordinate $\ell_e$ when $\mathrm{tgt}(e) = v$. -/
  | inEdge (e : BEdge) (h : G.tgt e = v) : G.IncidHalfEdge v
  /-- Attached unbounded ray at coordinate $0$ when $\mathrm{orig}(r) = v$. -/
  | ray (r : Ray) (h : G.rayOrigin r = v) : G.IncidHalfEdge v
variable (G : MetricGraph V BEdge Ray)

/-- Canonical bijection between `G.IncidHalfEdge v` and the disjoint union of incident fibers. -/
def incidHalfEdgeEquivSum (v : V) :
    G.IncidHalfEdge v ≃
      { e : BEdge // G.src e = v } ⊕ { e : BEdge // G.tgt e = v } ⊕
        { r : Ray // G.rayOrigin r = v } where
  toFun
    | .outEdge e h => .inl ⟨e, h⟩
    | .inEdge e h => .inr (.inl ⟨e, h⟩)
    | .ray r h => .inr (.inr ⟨r, h⟩)
  invFun
    | .inl ⟨e, h⟩ => .outEdge e h
    | .inr (.inl ⟨e, h⟩) => .inEdge e h
    | .inr (.inr ⟨r, h⟩) => .ray r h
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Definitional unfolding of `G.incidHalfEdgeEquivSum v` by half-edge constructor. -/
lemma incidHalfEdgeEquivSum_def (v : V) (h : G.IncidHalfEdge v) :
    G.incidHalfEdgeEquivSum v h = match h with
      | .outEdge e he => .inl ⟨e, he⟩ | .inEdge e he => .inr (.inl ⟨e, he⟩)
      | .ray r hr => .inr (.inr ⟨r, hr⟩) := by cases h <;> rfl

/-- Evaluation of `G.incidHalfEdgeEquivSum v` on an outgoing bounded half-edge. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_outEdge {v : V} (e : BEdge) (h : G.src e = v) :
    G.incidHalfEdgeEquivSum v (.outEdge e h) = .inl ⟨e, h⟩ := rfl

/-- Evaluation of `G.incidHalfEdgeEquivSum v` on an incoming bounded half-edge. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_inEdge {v : V} (e : BEdge) (h : G.tgt e = v) :
    G.incidHalfEdgeEquivSum v (.inEdge e h) = .inr (.inl ⟨e, h⟩) := rfl

/-- Evaluation of `G.incidHalfEdgeEquivSum v` on an attached unbounded ray. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_ray {v : V} (r : Ray) (h : G.rayOrigin r = v) :
    G.incidHalfEdgeEquivSum v (.ray r h) = .inr (.inr ⟨r, h⟩) := rfl

/-- Evaluation of `(G.incidHalfEdgeEquivSum v).symm` on the outgoing-edge summand. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_symm_inl {v : V} (e : { e : BEdge // G.src e = v }) :
    (G.incidHalfEdgeEquivSum v).symm (.inl e) = .outEdge e.val e.property := rfl

/-- Evaluation of `(G.incidHalfEdgeEquivSum v).symm` on the incoming-edge summand. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_symm_inr_inl {v : V}
    (e : { e : BEdge // G.tgt e = v }) :
    (G.incidHalfEdgeEquivSum v).symm (.inr (.inl e)) = .inEdge e.val e.property := rfl

/-- Evaluation of `(G.incidHalfEdgeEquivSum v).symm` on the attached-ray summand. -/
@[simp, grind =] lemma incidHalfEdgeEquivSum_symm_inr_inr {v : V}
    (r : { r : Ray // G.rayOrigin r = v }) :
    (G.incidHalfEdgeEquivSum v).symm (.inr (.inr r)) = .ray r.val r.property := rfl

/-- When `BEdge` and `Ray` are finite, `G.IncidHalfEdge v` is finite at every vertex `v`. -/
instance instFiniteIncidHalfEdge [Finite BEdge] [Finite Ray] (v : V) :
    Finite (G.IncidHalfEdge v) := Finite.of_equiv _ (G.incidHalfEdgeEquivSum v).symm

/-- When `BEdge` and `Ray` are countable, `G.IncidHalfEdge v` is countable at every vertex `v`. -/
instance instCountableIncidHalfEdge [Countable BEdge] [Countable Ray] (v : V) :
    Countable (G.IncidHalfEdge v) := (G.incidHalfEdgeEquivSum v).injective.countable

/-- Extended vertex degree $\mathrm{deg}_{\mathbb{N}_\infty}(v) = |\mathcal{H}(v)|$. -/
noncomputable def enatVertexDegree (v : V) : ℕ∞ := ENat.card (G.IncidHalfEdge v)

/-- Definitional unfolding of `G.enatVertexDegree v` as `ENat.card (G.IncidHalfEdge v)`. -/
lemma enatVertexDegree_def (v : V) : G.enatVertexDegree v = ENat.card (G.IncidHalfEdge v) := rfl

/-- Finite vertex degree $\mathrm{deg}(v) \in \mathbb{N}$ via `Nat.card` (`0` if infinite). -/
noncomputable def vertexDegree (v : V) : ℕ := Nat.card (G.IncidHalfEdge v)

/-- Definitional unfolding of `G.vertexDegree v` as `Nat.card (G.IncidHalfEdge v)`. -/
lemma vertexDegree_def (v : V) : G.vertexDegree v = Nat.card (G.IncidHalfEdge v) := rfl

/-- A vertex `v` has finite extended degree if and only if `G.IncidHalfEdge v` is finite. -/
theorem enatVertexDegree_lt_top_iff (v : V) :
    G.enatVertexDegree v < ⊤ ↔ Finite (G.IncidHalfEdge v) := by
  simp [enatVertexDegree, ENat.card_lt_top]

/-- When `G.IncidHalfEdge v` is finite, `enatVertexDegree v` equals `(G.vertexDegree v : ℕ∞)`. -/
theorem enatVertexDegree_eq_coe_vertexDegree (v : V) [Finite (G.IncidHalfEdge v)] :
    G.enatVertexDegree v = G.vertexDegree v := by
  cases nonempty_fintype (G.IncidHalfEdge v); simp [enatVertexDegree, vertexDegree]

/-- Finite-edge sum formula for `G.vertexDegree v`. -/
theorem vertexDegree_eq_card_filter_add [Fintype BEdge] [Fintype Ray] [DecidableEq V] (v : V) :
    G.vertexDegree v =
      Finset.card {e : BEdge | G.src e = v} + Finset.card {e : BEdge | G.tgt e = v} +
        Finset.card {r : Ray | G.rayOrigin r = v} := by
  rw [vertexDegree, Nat.card_congr (G.incidHalfEdgeEquivSum v), Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.add_assoc]

/-- Any self-loop at a finite-degree vertex `v` contributes at least `2` to `G.vertexDegree v`. -/
theorem two_le_vertexDegree_of_loop {v : V} [Finite (G.IncidHalfEdge v)] (e : BEdge)
    (hsrc : G.src e = v) (htgt : G.tgt e = v) : 2 ≤ G.vertexDegree v := by
  cases nonempty_fintype (G.IncidHalfEdge v)
  have : Nontrivial (G.IncidHalfEdge v) := ⟨⟨.outEdge e hsrc, .inEdge e htgt, fun h ↦ by cases h⟩⟩
  have hlt : 1 < Fintype.card (G.IncidHalfEdge v) := Fintype.one_lt_card
  simp only [vertexDegree, Nat.card_eq_fintype_card]; omega
end BasicDegree

section HalfEdgeIso
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}

/-- Transport of oriented incident half-edges along `φ : G₁.CombIso G₂` with `φ.vEquiv v₁ = v₂`. -/
noncomputable def CombIso.incidHalfEdgeMap (φ : G₁.CombIso G₂) {v₁ : V₁} {v₂ : V₂}
    (hv : φ.vEquiv v₁ = v₂) : G₁.IncidHalfEdge v₁ → G₂.IncidHalfEdge v₂
  | .outEdge e he => by
    classical
    exact if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
        G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
      .outEdge (φ.bEdgeEquiv e) (hc.1.trans ((congrArg φ.vEquiv he).trans hv))
    else .inEdge (φ.bEdgeEquiv e)
      (((φ.endpoints_or e).resolve_left hc).2.trans ((congrArg φ.vEquiv he).trans hv))
  | .inEdge e he => by
    classical
    exact if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
        G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
      .inEdge (φ.bEdgeEquiv e) (hc.2.trans ((congrArg φ.vEquiv he).trans hv))
    else .outEdge (φ.bEdgeEquiv e)
      (((φ.endpoints_or e).resolve_left hc).1.trans ((congrArg φ.vEquiv he).trans hv))
  | .ray r hr => .ray (φ.rayEquiv r) ((φ.rayOrigin_eq r).trans ((congrArg φ.vEquiv hr).trans hv))

/-- Transporting an incident half-edge along `φ` and `φ.symm` recovers the original half-edge. -/
lemma CombIso.incidHalfEdgeMap_symm_left_inv (φ : G₁.CombIso G₂) {v₁ : V₁} {v₂ : V₂}
    (hv : φ.vEquiv v₁ = v₂) (h : G₁.IncidHalfEdge v₁) :
    φ.symm.incidHalfEdgeMap (φ.vEquiv.symm_apply_eq.mpr hv.symm)
      (φ.incidHalfEdgeMap hv h) = h := by
  cases h with
  | outEdge e _ | inEdge e _ =>
    dsimp only [CombIso.incidHalfEdgeMap]
    split_ifs with hc₁ <;> dsimp only [CombIso.incidHalfEdgeMap] <;> split_ifs with hc₂
    · simp
    · exfalso; exact hc₂ (by simpa [Equiv.eq_symm_apply, eq_comm] using hc₁)
    · exfalso; exact hc₁ (by simpa [Equiv.eq_symm_apply, eq_comm] using hc₂)
    · simp
  | ray r _ => simp [CombIso.incidHalfEdgeMap]

/-- Bijection between incident half-edge sets induced by `φ : G₁.CombIso G₂`. -/
noncomputable def CombIso.incidHalfEdgeEquiv (φ : G₁.CombIso G₂) (v : V₁) :
    G₁.IncidHalfEdge v ≃ G₂.IncidHalfEdge (φ.vEquiv v) where
  toFun := φ.incidHalfEdgeMap rfl
  invFun := φ.symm.incidHalfEdgeMap (φ.vEquiv.symm_apply_apply v)
  left_inv := φ.incidHalfEdgeMap_symm_left_inv rfl
  right_inv := φ.symm.incidHalfEdgeMap_symm_left_inv (φ.vEquiv.symm_apply_apply v)

/-- Definitional unfolding of `φ.incidHalfEdgeEquiv v` in terms of `φ.incidHalfEdgeMap`. -/
lemma CombIso.incidHalfEdgeEquiv_def (φ : G₁.CombIso G₂) (v : V₁) (h : G₁.IncidHalfEdge v) :
    φ.incidHalfEdgeEquiv v h = φ.incidHalfEdgeMap rfl h := rfl

/-- Action of `φ.incidHalfEdgeMap` on an attached unbounded ray. -/
@[simp, grind =] lemma CombIso.incidHalfEdgeMap_ray (φ : G₁.CombIso G₂) {v₁ : V₁} {v₂ : V₂}
    (hv : φ.vEquiv v₁ = v₂) (r : Ray₁) (hr : G₁.rayOrigin r = v₁) :
    φ.incidHalfEdgeMap hv (.ray r hr) =
      .ray (φ.rayEquiv r) ((φ.rayOrigin_eq r).trans ((congrArg φ.vEquiv hr).trans hv)) := rfl

/-- Action of `φ.incidHalfEdgeEquiv` on an attached unbounded ray. -/
@[simp, grind =] lemma CombIso.incidHalfEdgeEquiv_ray (φ : G₁.CombIso G₂) {v : V₁}
    (r : Ray₁) (hr : G₁.rayOrigin r = v) :
    φ.incidHalfEdgeEquiv v (.ray r hr) =
      .ray (φ.rayEquiv r) ((φ.rayOrigin_eq r).trans (congrArg φ.vEquiv hr)) := rfl

/-- Evaluation of `φ.incidHalfEdgeEquiv` on an outgoing bounded half-edge by edge orientation. -/
lemma CombIso.incidHalfEdgeEquiv_outEdge [DecidableEq V₂] (φ : G₁.CombIso G₂) {v : V₁}
    (e : BEdge₁) (he : G₁.src e = v) :
    φ.incidHalfEdgeEquiv v (.outEdge e he) =
      if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
          G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
        .outEdge (φ.bEdgeEquiv e) (hc.1.trans (congrArg φ.vEquiv he))
      else .inEdge (φ.bEdgeEquiv e)
        (((φ.endpoints_or e).resolve_left hc).2.trans (congrArg φ.vEquiv he)) := by
  change φ.incidHalfEdgeMap rfl (.outEdge e he) = _
  dsimp only [CombIso.incidHalfEdgeMap]; split_ifs <;> rfl

/-- Evaluation of `φ.incidHalfEdgeEquiv` on an incoming bounded half-edge by edge orientation. -/
lemma CombIso.incidHalfEdgeEquiv_inEdge [DecidableEq V₂] (φ : G₁.CombIso G₂) {v : V₁}
    (e : BEdge₁) (he : G₁.tgt e = v) :
    φ.incidHalfEdgeEquiv v (.inEdge e he) =
      if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
          G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
        .inEdge (φ.bEdgeEquiv e) (hc.2.trans (congrArg φ.vEquiv he))
      else .outEdge (φ.bEdgeEquiv e)
        (((φ.endpoints_or e).resolve_left hc).1.trans (congrArg φ.vEquiv he)) := by
  change φ.incidHalfEdgeMap rfl (.inEdge e he) = _
  dsimp only [CombIso.incidHalfEdgeMap]; split_ifs <;> rfl

/-- Combinatorial metric-graph isomorphisms preserve extended vertex degrees. -/
@[simp, grind =] lemma CombIso.enatVertexDegree_eq (φ : G₁.CombIso G₂) (v : V₁) :
    G₂.enatVertexDegree (φ.vEquiv v) = G₁.enatVertexDegree v :=
  ENat.card_congr (φ.incidHalfEdgeEquiv v).symm

/-- Combinatorial metric-graph isomorphisms preserve finite vertex degrees. -/
@[simp, grind =] lemma CombIso.vertexDegree_eq (φ : G₁.CombIso G₂) (v : V₁) :
    G₂.vertexDegree (φ.vEquiv v) = G₁.vertexDegree v :=
  Nat.card_congr (φ.incidHalfEdgeEquiv v).symm
end HalfEdgeIso
end IncidenceAndDegree

end MetricGraph
