module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Hurewicz
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Topology.Connected.PathConnected

/-!
# The Neighborhood Complex and Polyhedron of a Simple Graph

For any simple graph `X : SimpleGraph V` on an arbitrary vertex type `V : Type u`, this module
defines:
1. the neighborhood precomplex `X.neighborhoodPrecomplex : PreAbstractSimplicialComplex V`, whose
   faces are the nonempty finite subsets of `V` possessing a common neighbor in `X`;
2. its canonical geometric realization `X.NeighborhoodRealization`, the polyhedron of
   `X.neighborhoodPrecomplex` inside `Realization (⊤ : AbstractSimplicialComplex V)`;
3. when every vertex of `X` has a neighbor (`hdom : ∀ v, ∃ u, X.Adj u v`), the abstract simplicial
   complex `X.neighborhoodComplex hdom : AbstractSimplicialComplex V`, the canonical homeomorphism
   `X.neighborhoodRealizationHomeomorph hdom`, and the induced isomorphisms on `FundamentalGroup`
   and singular `H₁`;
4. the characterization of path-connectedness of `X.NeighborhoodRealization` via `X.Connected` and
   `¬ X.IsBipartite`, together with the unconditional `k = 0` Lovász bound
   `PathConnectedSpace X.NeighborhoodRealization → (3 : ℕ∞) ≤ X.chromaticNumber`.

## Main declarations

* `SimpleGraph.neighborhoodPrecomplex`: neighborhood precomplex on `V`.
* `SimpleGraph.NeighborhoodRealization`: polyhedron of `X.neighborhoodPrecomplex`.
* `SimpleGraph.neighborhoodComplex`: neighborhood `AbstractSimplicialComplex` when every vertex has
  a neighbor.
* `SimpleGraph.neighborhoodRealizationHomeomorph`: homeomorphism with
  `Realization (X.neighborhoodComplex hdom)`.
* `SimpleGraph.pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite`:
  `X.Connected → ¬ X.IsBipartite → PathConnectedSpace X.NeighborhoodRealization`.
* `SimpleGraph.pathConnectedSpace_neighborhoodRealization_iff`: path-connectedness equivalence when
  every vertex has a neighbor and `Nonempty V`.
* `SimpleGraph.chromaticNumber_ge_three_of_pathConnectedSpace_neighborhoodRealization`:
  unconditional `k = 0` bound
  `PathConnectedSpace X.NeighborhoodRealization → 3 ≤ X.chromaticNumber`.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Set Topology TauCeti.SetLike

universe u

namespace SimpleGraph

variable {V : Type u} (X : SimpleGraph V)

/-- The **neighborhood precomplex** of a simple graph `X`: its faces are the nonempty finite vertex
sets `σ : Finset V` admitting a common neighbor `u : V` in `X`. -/
def neighborhoodPrecomplex : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∃ u : V, ∀ w ∈ σ, X.Adj u w}
  isRelLowerSet_faces := by
    rintro a ⟨hane, u, hu⟩
    exact ⟨hane, fun {b} hba hbne ↦ ⟨hbne, u, fun w hw ↦ hu w (hba hw)⟩⟩

@[simp, grind =]
theorem mem_neighborhoodPrecomplex_iff {σ : Finset V} :
    σ ∈ X.neighborhoodPrecomplex ↔ σ.Nonempty ∧ ∃ u : V, ∀ w ∈ σ, X.Adj u w :=
  Iff.rfl

/-- The **neighborhood realization** `|N(X)|` of `X`, realized as the polyhedron of
`X.neighborhoodPrecomplex` inside the weak realization of `⊤ : AbstractSimplicialComplex V`. -/
abbrev NeighborhoodRealization : Type u :=
  {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex V) //
    x.val.support ∈ X.neighborhoodPrecomplex}

/-- When every vertex of `X` has at least one neighbor, `X.neighborhoodPrecomplex` contains every
singleton and upgrades to an `AbstractSimplicialComplex V`. -/
def neighborhoodComplex (hdom : ∀ v : V, ∃ u : V, X.Adj u v) : AbstractSimplicialComplex V where
  faces := X.neighborhoodPrecomplex.faces
  isRelLowerSet_faces := X.neighborhoodPrecomplex.isRelLowerSet_faces
  singleton_mem v := by
    obtain ⟨u, huv⟩ := hdom v
    exact ⟨Finset.singleton_nonempty v, u, fun w hw ↦ Finset.mem_singleton.mp hw ▸ huv⟩

@[simp, grind =]
theorem mem_neighborhoodComplex_iff (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {σ : Finset V} :
    σ ∈ X.neighborhoodComplex hdom ↔ σ.Nonempty ∧ ∃ u : V, ∀ w ∈ σ, X.Adj u w :=
  Iff.rfl

theorem isEdge_neighborhoodComplex_iff (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {a b : V} :
    (X.neighborhoodComplex hdom).IsEdge a b ↔ ∃ u : V, X.Adj u a ∧ X.Adj u b := by
  classical
  rw [AbstractSimplicialComplex.isEdge_iff]
  constructor
  · rintro ⟨σ, hσ, ha, hb⟩
    obtain ⟨_, u, hu⟩ := (X.mem_neighborhoodComplex_iff hdom).mp hσ
    exact ⟨u, hu a ha, hu b hb⟩
  · rintro ⟨u, hua, hub⟩
    refine ⟨{a, b}, (X.mem_neighborhoodComplex_iff hdom).mpr ⟨Finset.insert_nonempty a {b}, u, ?_⟩,
      Finset.mem_insert_self a {b}, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hua
    · exact Finset.mem_singleton.mp hw' ▸ hub

theorem isTriangle_neighborhoodComplex_iff (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {a b c : V} :
    (X.neighborhoodComplex hdom).IsTriangle a b c ↔
      ∃ u : V, X.Adj u a ∧ X.Adj u b ∧ X.Adj u c := by
  classical
  rw [AbstractSimplicialComplex.isTriangle_iff]
  constructor
  · rintro ⟨σ, hσ, ha, hb, hc⟩
    obtain ⟨_, u, hu⟩ := (X.mem_neighborhoodComplex_iff hdom).mp hσ
    exact ⟨u, hu a ha, hu b hb, hu c hc⟩
  · rintro ⟨u, hua, hub, huc⟩
    refine ⟨{a, b, c},
      (X.mem_neighborhoodComplex_iff hdom).mpr ⟨Finset.insert_nonempty a {b, c}, u, ?_⟩,
      Finset.mem_insert_self a {b, c},
      Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact hua
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · exact hub
      · exact Finset.mem_singleton.mp hw2 ▸ huc

/-- Canonical homeomorphism between `X.NeighborhoodRealization` and
`AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom)` when every vertex of `X` has a
neighbor. -/
def neighborhoodRealizationHomeomorph (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    X.NeighborhoodRealization ≃ₜ
      AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom) := by
  classical
  exact (X.neighborhoodPrecomplex.realizationRelabelingHomeomorph
      (K := X.neighborhoodComplex hdom) (L := ⊤)
      (Function.Embedding.refl V)
      (by rw [Function.Embedding.coe_refl]; exact PreAbstractSimplicialComplex.map_id)
      rfl X.neighborhoodPrecomplex.le_top).symm

/-- Canonical vertex point in `X.NeighborhoodRealization` corresponding to `v : V` when every
vertex of `X` has a neighbor. -/
def neighborhoodVertex (hdom : ∀ v : V, ∃ u : V, X.Adj u v) (v : V) :
    X.NeighborhoodRealization :=
  (X.neighborhoodRealizationHomeomorph hdom).symm
    (AbstractSimplicialComplex.vertex (X.neighborhoodComplex hdom) v)

private def homeomorphFundamentalGroupMulEquiv {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Z ≃ₜ Y) (z₀ : Z) :
    FundamentalGroup Z z₀ ≃* FundamentalGroup Y (e z₀) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ z₀
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply z₀)
  left_inv g := by
    ext
    rw [FundamentalGroup.mapOfEq_apply]
    change (_root_.Path.Homotopic.Quotient.map
      (_root_.Path.Homotopic.Quotient.map g.asHom ⟨e, e.continuous⟩)
      ⟨e.symm, e.symm.continuous⟩).cast _ _ = g.asHom
    refine Quotient.inductionOn g.asHom fun p ↦ eq_of_heq ?_
    refine (_root_.Path.Homotopic.Quotient.cast_heq _ _).trans ?_
    exact _root_.Path.Homotopic.hpath_hext fun t ↦ by simp
  right_inv h := by
    ext
    change _root_.Path.Homotopic.Quotient.map
      ((FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply z₀) h).asHom)
      ⟨e, e.continuous⟩ = h.asHom
    rw [FundamentalGroup.mapOfEq_apply]
    refine Quotient.inductionOn h.asHom fun q ↦ eq_of_heq ?_
    rw [_root_.Path.Homotopic.Quotient.map_cast]
    refine (_root_.Path.Homotopic.Quotient.cast_heq _ _).trans ?_
    exact _root_.Path.Homotopic.hpath_hext fun t ↦ by simp
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ z₀).map_mul'

/-- Canonical group isomorphism identifying `(X.neighborhoodComplex hdom).EdgePathGroup v₀` with
`FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀)`. -/
def neighborhoodEdgePathGroupMulEquivFundamentalGroup
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) (v₀ : V) :
    (X.neighborhoodComplex hdom).EdgePathGroup v₀ ≃*
      FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀) :=
  ((X.neighborhoodComplex hdom).edgePathGroupMulEquivFundamentalGroup v₀).trans
    (homeomorphFundamentalGroupMulEquiv (X.neighborhoodRealizationHomeomorph hdom).symm _ )

/-- For path-connected `X.NeighborhoodRealization` with no isolated vertices, the abelianization of
`FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀)` is isomorphic as an
additive group to singular `H₁(X.NeighborhoodRealization; ULift.{u} ℤ)`. -/
def abelianizationNeighborhoodFundamentalGroupAddEquivSingularHomologyOne
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) [PathConnectedSpace X.NeighborhoodRealization] (v₀ : V) :
    Additive (Group.Abelianization
      (FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀))) ≃+
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj
          (TopCat.of X.NeighborhoodRealization)) := by
  have : PathConnectedSpace
      (AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom)) :=
    (X.neighborhoodRealizationHomeomorph hdom).surjective.pathConnectedSpace
      (X.neighborhoodRealizationHomeomorph hdom).continuous
  let eFG : FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀) ≃*
      FundamentalGroup (AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom))
        (AbstractSimplicialComplex.vertex (X.neighborhoodComplex hdom) v₀) :=
    (homeomorphFundamentalGroupMulEquiv (X.neighborhoodRealizationHomeomorph hdom).symm _).symm
  let e₁ := MulEquiv.toAdditive (MulEquiv.abelianizationCongr eFG)
  let e₂ := (X.neighborhoodComplex hdom).abelianizationFundamentalGroupAddEquivSingularHomologyOne
    v₀
  let eTop : TopCat.of X.NeighborhoodRealization ≅
      TopCat.of (AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom)) :=
    TopCat.isoOfHomeo (X.neighborhoodRealizationHomeomorph hdom)
  let e₃ := (((AlgebraicTopology.singularHomologyFunctor.{u}
    (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).mapIso eTop.symm).toLinearEquiv.toAddEquiv
  exact (e₁.trans e₂).trans e₃

/-- Every vertex of a connected non-bipartite graph has at least one neighbor. -/
theorem exists_adj_of_connected_not_isBipartite (hconn : X.Connected) (hnb : ¬ X.IsBipartite) :
    ∀ v : V, ∃ u : V, X.Adj u v := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnb (chromaticNumber_le_two_iff_isBipartite.mp
      ((X.chromaticNumber_le_one_of_subsingleton).trans (by norm_num)))
  intro v
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ huv _ => exact ⟨u, huv.symm⟩

private def walkOfEvenLengthToEdgePath (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {a b : V} (p : X.Walk a b), Even p.length → (X.neighborhoodComplex hdom).EdgePath a b
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, hp => absurd hp (by simp)
  | _, _, .cons h₁ (.cons h₂ p'), hp =>
    have hp' : Even p'.length := by
      simp only [Walk.length_cons] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k - 1, by omega⟩
    .cons ((X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨_, h₁.symm, h₂⟩)
      (walkOfEvenLengthToEdgePath hdom p' hp')

private theorem reachable_of_neighborhoodEdgePath (hdom : ∀ v : V, ∃ u : V, X.Adj u v)
    {a b : V} (p : (X.neighborhoodComplex hdom).EdgePath a b) : X.Reachable a b := by
  induction p with
  | nil => exact Reachable.refl _
  | cons h _ ih =>
    obtain ⟨u, hua, hub⟩ := (X.isEdge_neighborhoodComplex_iff hdom).mp h
    exact (hua.symm.reachable.trans hub.reachable).trans ih

/-- **Unconditional `k = 0` case of Lovász's neighborhood bound**: for any simple graph `X` on any
vertex type `V`, if `X.NeighborhoodRealization` is path-connected, then `3 ≤ X.chromaticNumber`
(equivalently, `¬ X.IsBipartite`). -/
theorem not_isBipartite_of_pathConnectedSpace_neighborhoodRealization
    [hpc : PathConnectedSpace X.NeighborhoodRealization] :
    ¬ X.IsBipartite := by
  rintro ⟨C⟩
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by
    rintro ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hmono : ∀ (x : X.NeighborhoodRealization) {w₁ w₂ : V},
      w₁ ∈ x.val.val.support → w₂ ∈ x.val.val.support → C w₁ = C w₂ := by
    intro x w₁ w₂ hw₁ hw₂
    obtain ⟨_, u, hu⟩ := X.mem_neighborhoodPrecomplex_iff.mp x.property
    have h1 : C u ≠ C w₁ := C.valid (hu w₁ hw₁)
    have h2' : C u ≠ C w₂ := C.valid (hu w₂ hw₂)
    rcases h2 (C u) with e0 | e0 <;> rcases h2 (C w₁) with e1 | e1 <;>
      rcases h2 (C w₂) with e2 | e2 <;> rw [e0, e1] at h1 <;> rw [e0, e2] at h2' <;>
      rw [e1, e2]
    all_goals first | exact absurd rfl h1 | exact absurd rfl h2'
  let U (i : Fin 2) : Set X.NeighborhoodRealization :=
    {x | ∃ w : V, C w = i ∧ 0 < x.val.val w}
  have hopen : ∀ i : Fin 2, IsOpen (U i) := by
    intro i
    have heq : U i = ⋃ (w : V) (_ : C w = i),
        Subtype.val ⁻¹' ((⊤ : AbstractSimplicialComplex V).openStarRealization w) := by
      ext x
      simp [U, AbstractSimplicialComplex.mem_openStarRealization]
    rw [heq]
    exact isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦
      ((⊤ : AbstractSimplicialComplex V).isOpen_openStarRealization w).preimage
        continuous_subtypeVal
  have hcov : univ ⊆ U 0 ∪ U 1 := by
    intro x _
    obtain ⟨w, hw⟩ := (X.mem_neighborhoodPrecomplex_iff.mp x.property).1
    have hpos : 0 < x.val.val w :=
      AbstractSimplicialComplex.Realization.pos_of_mem_support _ x.val hw
    rcases h2 (C w) with hc | hc
    · exact Or.inl ⟨w, hc, hpos⟩
    · exact Or.inr ⟨w, hc, hpos⟩
  have hdisj : Disjoint (U 0) (U 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨w₀, hw₀, hpos₀⟩ ⟨w₁, hw₁, hpos₁⟩
    have hm₀ : w₀ ∈ x.val.val.support := Finsupp.mem_support_iff.mpr hpos₀.ne'
    have hm₁ : w₁ ∈ x.val.val.support := Finsupp.mem_support_iff.mpr hpos₁.ne'
    have heq := hmono x hm₀ hm₁
    rw [hw₀, hw₁] at heq
    exact absurd heq (by decide)
  obtain ⟨x₀⟩ := hpc.nonempty
  obtain ⟨hne₀, u₀, hu₀⟩ := X.mem_neighborhoodPrecomplex_iff.mp x₀.property
  obtain ⟨w₀, hw₀⟩ := hne₀
  have hadj : X.Adj u₀ w₀ := hu₀ w₀ hw₀
  let pw : X.NeighborhoodRealization :=
    ⟨AbstractSimplicialComplex.vertex ⊤ w₀, by
      rw [AbstractSimplicialComplex.support_vertex, X.mem_neighborhoodPrecomplex_iff]
      exact ⟨Finset.singleton_nonempty w₀, u₀, fun z hz ↦ Finset.mem_singleton.mp hz ▸ hadj⟩⟩
  let pu : X.NeighborhoodRealization :=
    ⟨AbstractSimplicialComplex.vertex ⊤ u₀, by
      rw [AbstractSimplicialComplex.support_vertex, X.mem_neighborhoodPrecomplex_iff]
      exact ⟨Finset.singleton_nonempty u₀, w₀,
        fun z hz ↦ Finset.mem_singleton.mp hz ▸ hadj.symm⟩⟩
  have hpw_pos : 0 < pw.val.val w₀ := by simp [pw]
  have hpu_pos : 0 < pu.val.val u₀ := by simp [pu]
  have hne_col : C u₀ ≠ C w₀ := C.valid hadj
  have hU0 : (U 0).Nonempty := by
    rcases h2 (C w₀) with hcw | hcw
    · exact ⟨pw, w₀, hcw, hpw_pos⟩
    · rcases h2 (C u₀) with hcu | hcu
      · exact ⟨pu, u₀, hcu, hpu_pos⟩
      · exfalso; exact hne_col (hcu.trans hcw.symm)
  have hU1 : (U 1).Nonempty := by
    rcases h2 (C w₀) with hcw | hcw
    · rcases h2 (C u₀) with hcu | hcu
      · exfalso; exact hne_col (hcu.trans hcw.symm)
      · exact ⟨pu, u₀, hcu, hpu_pos⟩
    · exact ⟨pw, w₀, hcw, hpw_pos⟩
  obtain ⟨y₀, hy₀⟩ := hU0
  obtain ⟨y₁, hy₁⟩ := hU1
  let γ := PathConnectedSpace.somePath y₀ y₁
  have hconnI : _root_.IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
  obtain ⟨t, -, ht⟩ := hconnI (γ ⁻¹' U 0) (γ ⁻¹' U 1)
    ((hopen 0).preimage γ.continuous) ((hopen 1).preimage γ.continuous)
    (fun s _ ↦ hcov (mem_univ (γ s)))
    ⟨0, mem_univ 0, by simpa only [mem_preimage, γ.source] using hy₀⟩
    ⟨1, mem_univ 1, by simpa only [mem_preimage, γ.target] using hy₁⟩
  exact Set.disjoint_left.mp hdisj ht.1 ht.2

/-- If `X.NeighborhoodRealization` is path-connected, then `(3 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_three_of_pathConnectedSpace_neighborhoodRealization
    [PathConnectedSpace X.NeighborhoodRealization] :
    (3 : ℕ∞) ≤ X.chromaticNumber := by
  by_contra hlt
  have hle : X.chromaticNumber ≤ (2 : ℕ) :=
    Order.le_of_lt_add_one (not_le.mp hlt)
  exact X.not_isBipartite_of_pathConnectedSpace_neighborhoodRealization
    (chromaticNumber_le_two_iff_isBipartite.mp hle)

/-- If `X` is connected and non-bipartite, then `X.NeighborhoodRealization` is path-connected. -/
theorem pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) :
    PathConnectedSpace X.NeighborhoodRealization := by
  have hdom := X.exists_adj_of_connected_not_isBipartite hconn hnb
  rw [isBipartite_iff_forall_walk_even_length] at hnb
  push Not at hnb
  obtain ⟨w₀, loop, hodd⟩ := hnb
  have hedge_conn : ∀ v : V, Nonempty ((X.neighborhoodComplex hdom).EdgePath w₀ v) := by
    intro v
    obtain ⟨p⟩ := hconn w₀ v
    by_cases hp : Even p.length
    · exact ⟨walkOfEvenLengthToEdgePath X hdom p hp⟩
    · have hp_odd : Odd p.length := Nat.not_even_iff_odd.mp hp
      have hev : Even (loop.append p).length := by
        rw [Walk.length_append]
        exact hodd.add_odd hp_odd
      exact ⟨walkOfEvenLengthToEdgePath X hdom (loop.append p) hev⟩
  have hpcK : PathConnectedSpace
      (AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom)) :=
    (X.neighborhoodComplex hdom).pathConnectedSpace_realization_of_edgePath w₀ hedge_conn
  exact (X.neighborhoodRealizationHomeomorph hdom).symm.surjective.pathConnectedSpace
    (X.neighborhoodRealizationHomeomorph hdom).symm.continuous

/-- When `V` is nonempty and every vertex of `X` has a neighbor, `X.NeighborhoodRealization` is
path-connected if and only if `X` is connected and non-bipartite. -/
theorem pathConnectedSpace_neighborhoodRealization_iff [Nonempty V]
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    PathConnectedSpace X.NeighborhoodRealization ↔ X.Connected ∧ ¬ X.IsBipartite := by
  constructor
  · intro hpc
    have hnb : ¬ X.IsBipartite :=
      X.not_isBipartite_of_pathConnectedSpace_neighborhoodRealization
    have hpcK : PathConnectedSpace
        (AbstractSimplicialComplex.Realization (X.neighborhoodComplex hdom)) :=
      (X.neighborhoodRealizationHomeomorph hdom).surjective.pathConnectedSpace
        (X.neighborhoodRealizationHomeomorph hdom).continuous
    refine ⟨⟨fun u v ↦ ?_⟩, hnb⟩
    obtain ⟨ep⟩ :=
      (X.neighborhoodComplex hdom).nonempty_edgePath_of_pathConnectedSpace_realization u v
    exact reachable_of_neighborhoodEdgePath X hdom ep
  · rintro ⟨hconn, hnb⟩
    exact X.pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite hconn hnb

end SimpleGraph
