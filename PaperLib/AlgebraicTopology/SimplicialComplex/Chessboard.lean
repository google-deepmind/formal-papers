/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.RegularNeighborhood
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Chessboard Complexes: Combinatorics, Face Counts, Connectedness, and Closed-Star Covers

This module defines and develops the **chessboard complex** `chessboardComplex m k`
($\Delta_{m, k}$), the matching complex of the complete bipartite graph $K_{m, k}$ whose vertices
are squares $(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,k$ and whose faces are nonempty
placements of pairwise non-attacking rooks (pairwise distinct rows and pairwise distinct columns).

We also provide general reusable simplicial-complex utilities: bijective vertex relabeling
(`relabelEquiv`) and path-connectedness of geometric realizations from `1`-skeleton connectedness
(`pathConnectedSpace_realization_of_oneSkeleton_connected`).

For chessboard complexes, we establish:
1. **Combinatorics, flagness, and transpose symmetry**: `chessboardComplex m k` is the Whitney
   clique complex of the non-attacking rook graph `chessboardGraph m k`, has face cardinality at
   most $\min(m, k)$, and admits the transpose simplicial isomorphism `chessboardTransposeMap`
   inducing `Realization (chessboardComplex m k) ≃ₜ Realization (chessboardComplex k m)` and
   singular homology isomorphisms.
2. **Exact face counts and Euler characteristics**:
   $f_p(\Delta_{m, k}) = \binom{m}{p + 1}\binom{k}{p + 1}(p + 1)!$, yielding closed formulas
   $\chi(\Delta_{m, 2}) = m(3 - m)$ and $\chi(\Delta_{m, 3}) = m(m - 2)(m - 4)$ (with transpose
   counterparts).
3. **Path-connectedness**: `Realization (chessboardComplex m k)` is path-connected whenever
   $m \ge 2$, $k \ge 2$, and $m + k \ge 5$, sharply separated by the disconnected $2 \times 2$
   chessboard $\Delta_{2, 2}$.
4. **Closed-star covers and intersections**: for a fixed column $j_0 \in \mathrm{Fin}\,k$, the
   closed stars `chessboardStarVerts m k j₀ i` ($i \in \mathrm{Fin}\,m$) are contractible cones,
   cover every face of cardinality at most $d < m$, and have $s$-fold intersections
   ($\lvert s \rvert \ge 2$) simplicially isomorphic to $\Delta_{m - \lvert s \rvert,\, k - 1}$.
   Passing to the star-cover subcomplex `chessboardStarCoverSubcomplex` (which agrees with
   $\Delta_{m, k}$ on the $d$-skeleton whenever $d + 1 < m$) yields a canonical argmax regular
   open cover whose $1$-fold members are contractible and whose higher intersections are homotopy
   equivalent to $\lvert \Delta_{m - \lvert s \rvert,\, k - 1} \rvert$.

## Main declarations

- `AbstractSimplicialComplex.relabelEquiv`,
  `AbstractSimplicialComplex.relabelEquivHomeomorph`,
  `AbstractSimplicialComplex.pathConnectedSpace_realization_of_oneSkeleton_connected`:
  vertex relabeling and path-connectedness of geometric realizations from `1`-skeleton
  connectedness.
- `AbstractSimplicialComplex.chessboardGraph`,
  `AbstractSimplicialComplex.chessboardComplex`,
  `AbstractSimplicialComplex.chessboardComplex_eq_cliqueComplex`,
  `AbstractSimplicialComplex.isFlag_chessboardComplex`,
  `AbstractSimplicialComplex.card_le_min_of_mem_chessboardComplex`,
  `AbstractSimplicialComplex.chessboardTransposeMap`,
  `AbstractSimplicialComplex.chessboardTransposeHomeomorph`,
  `AbstractSimplicialComplex.chessboardTransposeSingularHomologyIso`:
  definition, flagness, dimension bound, and transpose symmetry of $\Delta_{m, k}$.
- `AbstractSimplicialComplex.faceCount_chessboardComplex`,
  `AbstractSimplicialComplex.eulerChar_chessboardComplex_two_right`,
  `AbstractSimplicialComplex.eulerChar_chessboardComplex_two_left`,
  `AbstractSimplicialComplex.eulerChar_chessboardComplex_three_right`,
  `AbstractSimplicialComplex.eulerChar_chessboardComplex_three_left`,
  `AbstractSimplicialComplex.oneSkeleton_chessboardComplex_connected`,
  `AbstractSimplicialComplex.pathConnectedSpace_realization_chessboardComplex`,
  `AbstractSimplicialComplex.not_connected_oneSkeleton_chessboardComplex_two_two`:
  exact face counts, Euler characteristics, path-connectedness, and the $(2, 2)$ witness.
- `AbstractSimplicialComplex.chessboardStarVerts`,
  `AbstractSimplicialComplex.isCone_restrict_chessboardStarVerts`,
  `AbstractSimplicialComplex.contractibleSpace_realization_restrict_chessboardStarVerts`,
  `AbstractSimplicialComplex.exists_subset_chessboardStarVerts_of_card_le`,
  `AbstractSimplicialComplex.biInter_chessboardStarVerts_eq`,
  `AbstractSimplicialComplex.chessboardStarInterHomeomorph`,
  `AbstractSimplicialComplex.chessboardStarCoverSubcomplex`,
  `AbstractSimplicialComplex.skeleton_chessboardStarCoverSubcomplex_eq`,
  `AbstractSimplicialComplex.iUnion_argmaxOpenNhds_chessboardStarVerts_eq_univ`,
  `AbstractSimplicialComplex.contractibleSpace_argmaxOpenNhds_chessboardStarVerts`,
  `AbstractSimplicialComplex.biInterArgmaxOpenNhdsChessboardStarVertsHomotopyEquiv`,
  `AbstractSimplicialComplex.isPathConnected_biInter_argmaxOpenNhds_chessboardStarVerts`,
  `AbstractSimplicialComplex.nonempty_biInter_argmaxOpenNhds_chessboardStarVerts`:
  closed-star covers, star-cover subcomplexes, and regular-neighborhood intersection models.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open Set Topology CategoryTheory Limits AlgebraicTopology TauCeti.SetLike
open PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-! ### 1. Vertex relabeling and path-connectedness from the `1`-skeleton -/

section GeneralSimplicial

variable {ι κ : Type*}

private def realizationHomeomorphOfEq {K L : AbstractSimplicialComplex ι} (h : K = L) :
    Realization K ≃ₜ Realization L :=
  h ▸ Homeomorph.refl _

private lemma finset_image_congr_decEq {α β : Type*} (d1 d2 : DecidableEq β) (f : α → β)
    (s : Finset α) : @Finset.image _ _ d1 f s = @Finset.image _ _ d2 f s := by
  cases Subsingleton.elim d1 d2; rfl

/-- Relabels the vertices of an abstract simplicial complex `K` along a bijection `e : ι ≃ κ`. -/
def relabelEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    AbstractSimplicialComplex κ where
  faces := {τ | τ.map e.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces.prop_of_mem hτ), ?_⟩
    intro σ hστ hσ
    exact K.isRelLowerSet_faces.mem_of_le hτ (Finset.map_subset_map.mpr hστ) hσ.map
  singleton_mem v := by
    simp only [Set.mem_ofPred_eq, Finset.map_singleton]
    exact K.singleton_mem (e.symm v)

/-- Definitional equation for `AbstractSimplicialComplex.relabelEquiv`. -/
theorem relabelEquiv_def (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    (K.relabelEquiv e).faces = {τ | τ.map e.symm.toEmbedding ∈ K} := by rfl

@[simp]
theorem mem_relabelEquiv_iff (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) (τ : Finset κ) :
    τ ∈ K.relabelEquiv e ↔ τ.map e.symm.toEmbedding ∈ K := Iff.rfl

/-- Forward simplicial map of a bijective vertex relabeling `e : ι ≃ κ`. -/
def relabelEquivMap [DecidableEq κ] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    SimplicialMap K.toPreAbstractSimplicialComplex
      (K.relabelEquiv e).toPreAbstractSimplicialComplex where
  toFun := e
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_relabelEquiv_iff]
    have heq : (σ.image e).map e.symm.toEmbedding = σ := by
      ext x; simp [Finset.mem_image]
    rw [heq]
    exact hσ

@[simp]
theorem coe_relabelEquivMap [DecidableEq κ] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    ⇑(K.relabelEquivMap e) = e := by rfl

/-- Inverse simplicial map of a bijective vertex relabeling `e : ι ≃ κ`. -/
def relabelEquivSymmMap [DecidableEq ι] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    SimplicialMap (K.relabelEquiv e).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := e.symm
  map_face' τ hτ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_relabelEquiv_iff] at hτ
    rw [mem_toPreAbstractSimplicialComplex]
    simpa [Finset.map_eq_image] using hτ

@[simp]
theorem coe_relabelEquivSymmMap [DecidableEq ι] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    ⇑(K.relabelEquivSymmMap e) = e.symm := by rfl

/-- Bijective vertex relabeling induces a homeomorphism of geometric realizations. -/
def relabelEquivHomeomorph (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    Realization K ≃ₜ Realization (K.relabelEquiv e) := by
  classical
  exact (K.relabelEquivMap e).realizationHomeomorph (K.relabelEquivSymmMap e)
    (DFunLike.ext _ _ fun x ↦ by simp)
    (DFunLike.ext _ _ fun x ↦ by simp)

/-- Relabeling preserves finiteness of the face set. -/
theorem finite_faces_relabelEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ)
    (hK : K.faces.Finite) : (K.relabelEquiv e).faces.Finite := by
  have heq : (K.relabelEquiv e).faces = (Finset.map e.toEmbedding) '' K.faces := by
    ext τ
    simp only [Set.mem_image, relabelEquiv_def, Set.mem_ofPred_eq]
    constructor
    · intro hτ
      exact ⟨τ.map e.symm.toEmbedding, hτ, by ext x; simp⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hback : (σ.map e.toEmbedding).map e.symm.toEmbedding = σ := by ext x; simp
      rw [hback]; exact hσ
  rw [heq]
  exact hK.image _

/-- Relabeling preserves the `p`-dimensional face count `faceCount`. -/
theorem faceCount_relabelEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) (p : ℕ) :
    (K.relabelEquiv e).faceCount p = K.faceCount p := by
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset κ | σ ∈ (K.relabelEquiv e).toPreAbstractSimplicialComplex ∧
      σ.card = p + 1} = (Finset.map e.toEmbedding) ''
      {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = p + 1} := by
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex,
      mem_relabelEquiv_iff]
    constructor
    · rintro ⟨hτ, hcard⟩
      exact ⟨τ.map e.symm.toEmbedding, ⟨hτ, by simpa using hcard⟩, by ext x; simp⟩
    · rintro ⟨σ, ⟨hσ, hcard⟩, rfl⟩
      have hback : (σ.map e.toEmbedding).map e.symm.toEmbedding = σ := by ext x; simp
      exact ⟨by rw [hback]; exact hσ, by simpa using hcard⟩
  rw [heq]
  exact Set.ncard_image_of_injective _ (Finset.map_injective e.toEmbedding)

/-- Relabeling preserves the combinatorial Euler characteristic `eulerChar`. -/
theorem eulerChar_relabelEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    (K.relabelEquiv e).eulerChar = K.eulerChar := by
  rw [eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
    eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]
  let φ : Face K.toPreAbstractSimplicialComplex ≃
      Face (K.relabelEquiv e).toPreAbstractSimplicialComplex :=
    { toFun := fun σ ↦ ⟨σ.val.map e.toEmbedding, by
        rw [mem_toPreAbstractSimplicialComplex, mem_relabelEquiv_iff]
        have hback : (σ.val.map e.toEmbedding).map e.symm.toEmbedding = σ.val := by ext x; simp
        rw [hback]; exact σ.property⟩
      invFun := fun τ ↦ ⟨τ.val.map e.symm.toEmbedding, τ.property⟩
      left_inv := fun σ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun τ ↦ Subtype.ext (by ext x; simp) }
  rw [← finsum_comp_equiv φ]
  exact finsum_congr fun σ ↦ by simp [φ]

/-- Relabeling commutes with taking the `1`-skeleton graph. -/
theorem oneSkeleton_relabelEquiv_adj (K : AbstractSimplicialComplex ι) (e : ι ≃ κ)
    (u v : κ) :
    (K.relabelEquiv e).oneSkeleton.Adj u v ↔ K.oneSkeleton.Adj (e.symm u) (e.symm v) := by
  classical
  simp only [oneSkeleton_adj, mem_relabelEquiv_iff]
  refine and_congr (by simp [e.symm.injective.eq_iff]) ?_
  have hpair : ({u, v} : Finset κ).map e.symm.toEmbedding = {e.symm u, e.symm v} := by
    ext x; simp
  rw [hpair]

/-- Relabeling preserves `1`-skeleton connectedness. -/
theorem oneSkeleton_relabelEquiv_connected (K : AbstractSimplicialComplex ι) (e : ι ≃ κ)
    (h : K.oneSkeleton.Connected) : (K.relabelEquiv e).oneSkeleton.Connected := by
  let iso : K.oneSkeleton ≃g (K.relabelEquiv e).oneSkeleton :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by rw [oneSkeleton_relabelEquiv_adj]; simp }
  exact iso.connected_iff.mp h

/-- Any two points supported in a common face `σ ∈ K` are joined by a straight-line path in
`Realization K`. -/
private lemma joined_of_mem_standardSimplex {K : AbstractSimplicialComplex ι} (σ : Face K)
    (x y : StandardSimplex σ.val) :
    Joined (faceInclusion K σ x) (faceInclusion K σ y) := by
  classical
  have hconv : Convex ℝ (convexHull ℝ (Finset.image (fun v : ι ↦ Finsupp.single v (1 : ℝ)) σ.val :
      Set (ι →₀ ℝ))) := convex_convexHull ℝ _
  let γ : Path (faceInclusion K σ x) (faceInclusion K σ y) :=
    { toFun := fun t ↦ faceInclusion K σ
        ⟨(1 - (t : ℝ)) • x.val + (t : ℝ) • y.val,
          hconv x.property y.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel
              (1 : ℝ) (t : ℝ))⟩
      continuous_toFun := by
        refine (continuous_faceInclusion K σ).comp ?_
        refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
        have hlin : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) * x.val v +
            (t : ℝ) * y.val v) :=
          by fun_prop
        exact hlin.congr fun t ↦ by simp
      source' := Subtype.ext (by simp [faceInclusion_val])
      target' := Subtype.ext (by simp [faceInclusion_val]) }
  exact ⟨γ⟩

/-- Every point `x : Realization K` is joined by a path to `vertex K v` for any
`v ∈ x.1.support`. -/
private lemma joined_vertex_of_mem_support {K : AbstractSimplicialComplex ι} (x : Realization K)
    {v : ι} (hv : v ∈ x.val.support) : Joined x (vertex K v) := by
  classical
  let σ : Face K := carrier K x
  let x' : StandardSimplex σ.val := ⟨x.val, mem_convexHull_carrier K x⟩
  have hvσ : v ∈ σ.val := by simpa [σ, carrier_val] using hv
  let v' : StandardSimplex σ.val := ⟨Finsupp.single v 1,
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvσ))⟩
  have hx : faceInclusion K σ x' = x := Subtype.ext (faceInclusion_val K σ x')
  have hv_eq : faceInclusion K σ v' = vertex K v := Subtype.ext (by simp [faceInclusion_val, v'])
  simpa only [hx, hv_eq] using joined_of_mem_standardSimplex σ x' v'

/-- Adjacent vertices in `K.oneSkeleton` are joined by a path in `Realization K`. -/
private lemma joined_vertex_of_oneSkeleton_adj {K : AbstractSimplicialComplex ι} {u v : ι}
    (hadj : K.oneSkeleton.Adj u v) : Joined (vertex K u) (vertex K v) := by
  classical
  have hmem : ({u, v} : Finset ι) ∈ K := (oneSkeleton_adj.mp hadj).2
  let σ : Face K := ⟨{u, v}, hmem⟩
  let u' : StandardSimplex σ.val := ⟨Finsupp.single u 1, subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self u {v})))⟩
  let v' : StandardSimplex σ.val := ⟨Finsupp.single v 1, subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))⟩
  have hu : faceInclusion K σ u' = vertex K u := Subtype.ext (by simp [faceInclusion_val, u'])
  have hv : faceInclusion K σ v' = vertex K v := Subtype.ext (by simp [faceInclusion_val, v'])
  simpa only [hu, hv] using joined_of_mem_standardSimplex σ u' v'

/-- **Path-connectedness from `1`-skeleton connectedness.** If the `1`-skeleton simple graph
`K.oneSkeleton` is connected, then the geometric realization `Realization K` is path-connected. -/
theorem pathConnectedSpace_realization_of_oneSkeleton_connected {K : AbstractSimplicialComplex ι}
    (h : K.oneSkeleton.Connected) : PathConnectedSpace (Realization K) := by
  obtain ⟨v₀⟩ := h.nonempty
  refine ⟨⟨vertex K v₀⟩, fun x y ↦ ?_⟩
  obtain ⟨u, hu⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K y)
  have hwalk : ∀ {a b : ι}, K.oneSkeleton.Walk a b → Joined (vertex K a) (vertex K b) := by
    intro a b p
    induction p with
    | nil => exact Joined.refl _
    | cons hadj _ ih => exact (joined_vertex_of_oneSkeleton_adj hadj).trans ih
  exact (joined_vertex_of_mem_support x hu).trans
    ((hwalk (h u v).some).trans (joined_vertex_of_mem_support y hv).symm)

end GeneralSimplicial

/-! ### 2. Chessboard graphs, chessboard complexes, flagness, and transpose symmetry -/

section ChessboardDef

/-- The non-attacking rook graph on the `m × k` chessboard: two squares `(i₁, j₁)` and `(i₂, j₂)`
are adjacent iff they lie in distinct rows (`i₁ ≠ i₂`) and distinct columns (`j₁ ≠ j₂`). -/
def chessboardGraph (m k : ℕ) : SimpleGraph (Fin m × Fin k) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

/-- Definitional equation for `AbstractSimplicialComplex.chessboardGraph`. -/
theorem chessboardGraph_def (m k : ℕ) :
    chessboardGraph m k =
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2 ≠ v.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ } := by rfl

@[simp, grind =]
theorem chessboardGraph_adj (m k : ℕ) (u v : Fin m × Fin k) :
    (chessboardGraph m k).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- The **chessboard complex** $\Delta_{m, k}$ (matching complex of $K_{m, k}$): the abstract
simplicial complex on `Fin m × Fin k` whose faces are nonempty finite placements of pairwise
non-attacking rooks (pairwise distinct rows and pairwise distinct columns). -/
def chessboardComplex (m k : ℕ) : AbstractSimplicialComplex (Fin m × Fin k) where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2}
  isRelLowerSet_faces := by
    intro σ ⟨hσ, hpair⟩
    refine ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, fun a ha b hb hab ↦ hpair a (hτσ ha) b (hτσ hb) hab⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun a ha b hb hab ↦ by
    rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab⟩

/-- Definitional equation for `AbstractSimplicialComplex.chessboardComplex`. -/
theorem chessboardComplex_def (m k : ℕ) :
    (chessboardComplex m k).faces =
      {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2} := by rfl

@[simp, grind =]
theorem mem_chessboardComplex_iff {m k : ℕ} {σ : Finset (Fin m × Fin k)} :
    σ ∈ chessboardComplex m k ↔
      σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 := Iff.rfl

theorem singleton_mem_chessboardComplex (m k : ℕ) (v : Fin m × Fin k) :
    ({v} : Finset (Fin m × Fin k)) ∈ chessboardComplex m k :=
  (chessboardComplex m k).singleton_mem v

theorem pair_mem_chessboardComplex_iff {m k : ℕ} {u v : Fin m × Fin k} :
    ({u, v} : Finset (Fin m × Fin k)) ∈ chessboardComplex m k ↔
      u = v ∨ (u.1 ≠ v.1 ∧ u.2 ≠ v.2) := by
  rw [mem_chessboardComplex_iff]
  constructor
  · rintro ⟨_, hpair⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (hpair u (by simp) v (by simp) huv)
  · rintro (rfl | ⟨h1, h2⟩)
    · simp
    · refine ⟨Finset.insert_nonempty _ _, fun a ha b hb hab ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨h1, h2⟩
      · exact ⟨h1.symm, h2.symm⟩
      · exact absurd rfl hab

/-- Membership criterion for a triple `{u, v, w}` in `chessboardComplex m k`. -/
theorem triple_mem_chessboardComplex_iff {m k : ℕ} {u v w : Fin m × Fin k} :
    ({u, v, w} : Finset (Fin m × Fin k)) ∈ chessboardComplex m k ↔
      (u = v ∨ (u.1 ≠ v.1 ∧ u.2 ≠ v.2)) ∧
      (u = w ∨ (u.1 ≠ w.1 ∧ u.2 ≠ w.2)) ∧
      (v = w ∨ (v.1 ≠ w.1 ∧ v.2 ≠ w.2)) := by
  rw [mem_chessboardComplex_iff]
  constructor
  · rintro ⟨_, hpair⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : u = v; · exact Or.inl h
      · exact Or.inr (hpair u (by simp) v (by simp) h)
    · by_cases h : u = w; · exact Or.inl h
      · exact Or.inr (hpair u (by simp) w (by simp) h)
    · by_cases h : v = w; · exact Or.inl h
      · exact Or.inr (hpair v (by simp) w (by simp) h)
  · rintro ⟨huv, huw, hvw⟩
    refine ⟨Finset.insert_nonempty _ _, fun a ha b hb hab ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact huv.resolve_left hab
    · exact huw.resolve_left hab
    · exact (huv.resolve_left hab.symm).imp Ne.symm Ne.symm
    · exact absurd rfl hab
    · exact hvw.resolve_left hab
    · exact (huw.resolve_left hab.symm).imp Ne.symm Ne.symm
    · exact (hvw.resolve_left hab.symm).imp Ne.symm Ne.symm
    · exact absurd rfl hab

/-- `chessboardComplex m k` is the Whitney clique complex of the non-attacking rook graph
`chessboardGraph m k`. -/
theorem chessboardComplex_eq_cliqueComplex (m k : ℕ) :
    chessboardComplex m k = (chessboardGraph m k).cliqueComplex := by
  apply SetLike.ext
  intro σ
  rw [mem_chessboardComplex_iff, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, chessboardGraph_adj]

/-- The `1`-skeleton of `chessboardComplex m k` is `chessboardGraph m k`. -/
@[simp]
theorem oneSkeleton_chessboardComplex (m k : ℕ) :
    (chessboardComplex m k).oneSkeleton = chessboardGraph m k := by
  rw [chessboardComplex_eq_cliqueComplex, SimpleGraph.oneSkeleton_cliqueComplex]

/-- Every chessboard complex `chessboardComplex m k` is a flag complex. -/
theorem isFlag_chessboardComplex (m k : ℕ) : (chessboardComplex m k).IsFlag := by
  rw [chessboardComplex_eq_cliqueComplex]
  exact SimpleGraph.isFlag_cliqueComplex (chessboardGraph m k)

/-- Every face of `chessboardComplex m k` has cardinality at most `m`. -/
theorem card_le_left_of_mem_chessboardComplex {m k : ℕ} {σ : Finset (Fin m × Fin k)}
    (hσ : σ ∈ chessboardComplex m k) : σ.card ≤ m := by
  have hinj : Set.InjOn Prod.fst (σ : Set (Fin m × Fin k)) := fun a ha b hb hfst ↦ by
    by_contra hab
    exact ((mem_chessboardComplex_iff.mp hσ).2 a ha b hb hab).1 hfst
  calc
    σ.card = (σ.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := Finset.card_fin m

/-- Every face of `chessboardComplex m k` has cardinality at most `k`. -/
theorem card_le_right_of_mem_chessboardComplex {m k : ℕ} {σ : Finset (Fin m × Fin k)}
    (hσ : σ ∈ chessboardComplex m k) : σ.card ≤ k := by
  have hinj : Set.InjOn Prod.snd (σ : Set (Fin m × Fin k)) := fun a ha b hb hsnd ↦ by
    by_contra hab
    exact ((mem_chessboardComplex_iff.mp hσ).2 a ha b hb hab).2 hsnd
  calc
    σ.card = (σ.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := Finset.card_fin k

/-- Every face of `chessboardComplex m k` has cardinality at most `min m k`. -/
theorem card_le_min_of_mem_chessboardComplex {m k : ℕ} {σ : Finset (Fin m × Fin k)}
    (hσ : σ ∈ chessboardComplex m k) : σ.card ≤ min m k :=
  le_min (card_le_left_of_mem_chessboardComplex hσ) (card_le_right_of_mem_chessboardComplex hσ)

/-- The face set of `chessboardComplex m k` is finite. -/
theorem finite_faces_chessboardComplex (m k : ℕ) : (chessboardComplex m k).faces.Finite :=
  Set.toFinite _

instance instFiniteFaceChessboardComplex (m k : ℕ) :
    Finite (Face (chessboardComplex m k)) :=
  finite_faces_chessboardComplex m k

/-- Transpose simplicial map `Δ_{m, k} → Δ_{k, m}` given on vertices by `Prod.swap`. -/
def chessboardTransposeMap (m k : ℕ) :
    SimplicialMap (chessboardComplex m k).toPreAbstractSimplicialComplex
      (chessboardComplex k m).toPreAbstractSimplicialComplex where
  toFun := Prod.swap
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_chessboardComplex_iff] at hσ ⊢
    refine ⟨hσ.1.image Prod.swap, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    have hne : a' ≠ b' := fun h ↦ hab (congrArg Prod.swap h)
    have ⟨h1, h2⟩ := hσ.2 a' ha' b' hb' hne
    exact ⟨h2, h1⟩

@[simp]
theorem coe_chessboardTransposeMap (m k : ℕ) :
    ⇑(chessboardTransposeMap m k) = Prod.swap := by rfl

/-- Transpose symmetry homeomorphism `|Δ_{m, k}| ≃ₜ |Δ_{k, m}|`. -/
def chessboardTransposeHomeomorph (m k : ℕ) :
    Realization (chessboardComplex m k) ≃ₜ Realization (chessboardComplex k m) :=
  (chessboardTransposeMap m k).realizationHomeomorph (chessboardTransposeMap k m)
    (DFunLike.ext _ _ fun x ↦ by simp)
    (DFunLike.ext _ _ fun x ↦ by simp)

/-- Transpose symmetry induces an isomorphism on singular homology in every degree `q` with
coefficients in any object `M` of a preadditive category `C` with coproducts and homology. -/
def chessboardTransposeSingularHomologyIso (m k : ℕ)
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).obj (TopCat.of (Realization (chessboardComplex m k))) ≅
      ((singularHomologyFunctor C q).obj M).obj
        (TopCat.of (Realization (chessboardComplex k m))) :=
  (chessboardTransposeHomeomorph m k).toHomotopyEquiv.singularHomologyIso M q

/-- Relabeling `chessboardComplex m k` by `Equiv.prodComm` yields `chessboardComplex k m`. -/
private lemma relabelEquiv_chessboardComplex_prodComm (m k : ℕ) :
    (chessboardComplex m k).relabelEquiv (Equiv.prodComm (Fin m) (Fin k)) =
      chessboardComplex k m := by
  apply SetLike.ext
  intro τ
  rw [mem_relabelEquiv_iff, mem_chessboardComplex_iff, mem_chessboardComplex_iff]
  refine and_congr Finset.map_nonempty ?_
  constructor
  · intro h a ha b hb hab
    have ha' : (a.2, a.1) ∈ τ.map (Equiv.prodComm (Fin m) (Fin k)).symm.toEmbedding :=
      Finset.mem_map.mpr ⟨a, ha, rfl⟩
    have hb' : (b.2, b.1) ∈ τ.map (Equiv.prodComm (Fin m) (Fin k)).symm.toEmbedding :=
      Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hne : (a.2, a.1) ≠ (b.2, b.1) := fun h' ↦ hab (Prod.swap_injective h')
    exact (h _ ha' _ hb' hne).symm
  · intro h a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have hne : a' ≠ b' := fun h' ↦ hab (by rw [h'])
    exact (h a' ha' b' hb' hne).symm

/-- Transpose symmetry preserves `p`-dimensional face counts. -/
theorem faceCount_chessboardComplex_comm (m k p : ℕ) :
    (chessboardComplex m k).faceCount p = (chessboardComplex k m).faceCount p := by
  rw [← relabelEquiv_chessboardComplex_prodComm m k, faceCount_relabelEquiv]

/-- Transpose symmetry preserves the Euler characteristic. -/
theorem eulerChar_chessboardComplex_comm (m k : ℕ) :
    (chessboardComplex m k).eulerChar = (chessboardComplex k m).eulerChar := by
  rw [← relabelEquiv_chessboardComplex_prodComm m k, eulerChar_relabelEquiv]

end ChessboardDef

/-! ### 3. Face counts, Euler characteristics, and path-connectedness -/

section FaceCountsAndConnectedness

/-- Exact face count of `chessboardComplex m k`: the number of `p`-simplices (`(p + 1)`-element
rook placements) equals `m.choose (p + 1) * k.choose (p + 1) * (p + 1)!`. -/
theorem faceCount_chessboardComplex (m k p : ℕ) :
    (chessboardComplex m k).faceCount p =
      m.choose (p + 1) * k.choose (p + 1) * (p + 1).factorial := by
  classical
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  let S := {σ : Finset (Fin m × Fin k) // σ ∈ chessboardComplex m k ∧ σ.card = p + 1}
  let P := Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin m))
  let Q := Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin k))
  let T := Σ (R : P) (C : Q), ↥R.val ≃ ↥C.val
  have hncard : Set.ncard {σ : Finset (Fin m × Fin k) |
      σ ∈ (chessboardComplex m k).toPreAbstractSimplicialComplex ∧ σ.card = p + 1} =
      Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hncard]
  let toT : S → T := fun ⟨σ, hσ, hcard⟩ ↦
    have hinj1 : Set.InjOn Prod.fst (σ : Set (Fin m × Fin k)) := fun a ha b hb hfst ↦ by
      by_contra hab; exact ((mem_chessboardComplex_iff.mp hσ).2 a ha b hb hab).1 hfst
    have hinj2 : Set.InjOn Prod.snd (σ : Set (Fin m × Fin k)) := fun a ha b hb hsnd ↦ by
      by_contra hab; exact ((mem_chessboardComplex_iff.mp hσ).2 a ha b hb hab).2 hsnd
    let R : P := ⟨σ.image Prod.fst, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injOn hinj1).trans hcard⟩⟩
    let C : Q := ⟨σ.image Prod.snd, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injOn hinj2).trans hcard⟩⟩
    have huniq1 : ∀ r : ↥R.val, ∃! c : ↥C.val, (r.val, c.val) ∈ σ := fun r ↦ by
      obtain ⟨v, hv, hvr⟩ := Finset.mem_image.mp r.property
      refine ⟨⟨v.2, Finset.mem_image_of_mem Prod.snd hv⟩, by rwa [← hvr], ?_⟩
      rintro ⟨c, _⟩ hc
      exact Subtype.ext (congrArg Prod.snd (hinj1 hc hv hvr.symm))
    have huniq2 : ∀ c : ↥C.val, ∃! r : ↥R.val, (r.val, c.val) ∈ σ := fun c ↦ by
      obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp c.property
      refine ⟨⟨v.1, Finset.mem_image_of_mem Prod.fst hv⟩, by rwa [← hvc], ?_⟩
      rintro ⟨r, _⟩ hr
      exact Subtype.ext (congrArg Prod.fst (hinj2 hr hv hvc.symm))
    ⟨R, C, { toFun := fun r ↦ (huniq1 r).choose
             invFun := fun c ↦ (huniq2 c).choose
             left_inv := fun r ↦ (huniq2 (huniq1 r).choose).unique
               (huniq2 (huniq1 r).choose).choose_spec.1 (huniq1 r).choose_spec.1
             right_inv := fun c ↦ (huniq1 (huniq2 c).choose).unique
               (huniq1 (huniq2 c).choose).choose_spec.1 (huniq2 c).choose_spec.1 }⟩
  let fromT : T → S := fun t ↦
    let σ : Finset (Fin m × Fin k) := Finset.univ.image fun r : ↥t.1.val ↦ (r.val, (t.2.2 r).val)
    have hRcard : t.1.val.card = p + 1 := (Finset.mem_powersetCard.mp t.1.property).2
    have hσ_card : σ.card = p + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Prod.fst h)),
        Finset.card_univ, Fintype.card_coe, hRcard]
    have hσ_mem : σ ∈ chessboardComplex m k := by
      rw [mem_chessboardComplex_iff]
      refine ⟨Finset.card_pos.mp (by omega), fun a ha b hb hab ↦ ?_⟩
      obtain ⟨ra, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨rb, -, rfl⟩ := Finset.mem_image.mp hb
      have hr : ra ≠ rb := fun h ↦ hab (by rw [h])
      exact ⟨fun h ↦ hr (Subtype.ext h), fun h ↦ hr (t.2.2.injective (Subtype.ext h))⟩
    ⟨σ, hσ_mem, hσ_card⟩
  have hmem_toT : ∀ (s : S) (r : ↥(toT s).1.val), (r.val, ((toT s).2.2 r).val) ∈ s.val :=
      fun s r ↦ by
    rcases s with ⟨σ, hσ, hcard⟩
    exact (Exists.choose_spec (p := fun c : ↥(toT ⟨σ, hσ, hcard⟩).2.1.val ↦
      (r.val, c.val) ∈ σ ∧ ∀ y, (r.val, y.val) ∈ σ → y = c) _).1
  have e : S ≃ T :=
    { toFun := toT
      invFun := fromT
      left_inv := fun ⟨σ, hσ, hcard⟩ ↦ by
        apply Subtype.ext
        ext ⟨r, c⟩
        simp only [fromT, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨r', hr'⟩, heq⟩
          have h1 : r' = r := congrArg Prod.fst heq
          have h2 : _ = c := congrArg Prod.snd heq
          subst h1; subst h2
          exact hmem_toT ⟨σ, hσ, hcard⟩ ⟨r', hr'⟩
        · intro hrc
          have hr : r ∈ (toT ⟨σ, hσ, hcard⟩).1.val := Finset.mem_image_of_mem Prod.fst hrc
          have hmem := hmem_toT ⟨σ, hσ, hcard⟩ ⟨r, hr⟩
          have hc : ((toT ⟨σ, hσ, hcard⟩).2.2 ⟨r, hr⟩).val = c := by
            by_contra hne
            have hne' : (r, ((toT ⟨σ, hσ, hcard⟩).2.2 ⟨r, hr⟩).val) ≠ (r, c) :=
              fun h ↦ hne (congrArg Prod.snd h)
            exact ((mem_chessboardComplex_iff.mp hσ).2 _ hmem _ hrc hne').1 rfl
          exact ⟨⟨r, hr⟩, Prod.ext rfl hc⟩
      right_inv := fun ⟨R, C, f⟩ ↦ by
        have hR : (fromT ⟨R, C, f⟩).val.image Prod.fst = R.val := by
          ext r
          simp only [fromT, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hr ↦ ⟨⟨r, hr⟩, rfl⟩⟩
        have hC : (fromT ⟨R, C, f⟩).val.image Prod.snd = C.val := by
          ext c
          simp only [fromT, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (f a).property, fun hc ↦ ⟨f.symm ⟨c, hc⟩, by simp⟩⟩
        have hR' : (toT (fromT ⟨R, C, f⟩)).1 = R := Subtype.ext hR
        have hC' : (toT (fromT ⟨R, C, f⟩)).2.1 = C := Subtype.ext hC
        have hmem_all := hmem_toT (fromT ⟨R, C, f⟩)
        generalize ht : toT (fromT ⟨R, C, f⟩) = t at hR' hC' hmem_all ⊢
        rcases t with ⟨R', C', f'⟩
        dsimp only at hR' hC' hmem_all
        subst hR'; subst hC'
        congr 1
        congr 1
        refine Equiv.ext fun ⟨r, hr⟩ ↦ Subtype.ext ?_
        have hmem := hmem_all ⟨r, hr⟩
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
        have hxr : x = ⟨r, hr⟩ := Subtype.ext (congrArg Prod.fst hx)
        have hsnd : (f x).val = (f' ⟨r, hr⟩).val := congrArg Prod.snd hx
        exact hsnd.symm.trans (by rw [hxr]) }
  rw [Fintype.card_congr e]
  simp only [T, Fintype.card_sigma]
  have hinner : ∀ (R : P) (C : Q), Fintype.card (↥R.val ≃ ↥C.val) = (p + 1).factorial := by
    intro R C
    have hR : Fintype.card ↥R.val = p + 1 := by
      rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp R.property).2
    have hC : Fintype.card ↥C.val = p + 1 := by
      rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp C.property).2
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hR)
      (Fintype.equivFinOfCardEq hC)), Fintype.card_perm, Fintype.card_fin]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hP : Fintype.card P = m.choose (p + 1) := by simp [P]
  have hQ : Fintype.card Q = k.choose (p + 1) := by simp [Q]
  rw [hP, hQ, mul_assoc]

/-- `chessboardComplex m k` has `m * k` vertices (`0`-faces). -/
@[simp]
theorem faceCount_chessboardComplex_zero (m k : ℕ) :
    (chessboardComplex m k).faceCount 0 = m * k := by
  simp [faceCount_chessboardComplex]

/-- Euler characteristic of `Δ_{m, 2}`: `χ(Δ_{m, 2}) = m(3 - m)`. -/
theorem eulerChar_chessboardComplex_two_right (m : ℕ) :
    (chessboardComplex m 2).eulerChar = (m : ℤ) * (3 - m) := by
  have hd : ∀ σ ∈ chessboardComplex m 2, σ.card ≤ 2 := fun σ hσ ↦
    card_le_right_of_mem_chessboardComplex hσ
  rw [(chessboardComplex m 2).eulerChar_eq_sum_faceCount (finite_faces_chessboardComplex m 2) hd,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : (chessboardComplex m 2).faceCount 0 = 2 * m := by
    rw [faceCount_chessboardComplex_zero]; ring
  have hf1 : (chessboardComplex m 2).faceCount 1 = m * (m - 1) := by
    rw [faceCount_chessboardComplex]
    have hc : Nat.choose 2 2 = 1 := by decide
    have hfac : Nat.factorial 2 = 2 := by decide
    rw [show 1 + 1 = 2 from rfl, hc, hfac, mul_one, Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  rw [hf0, hf1]
  have hsub : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    cases m with
    | zero => simp
    | succ n => push_cast; ring
  simp only [pow_zero, one_mul, pow_one, neg_mul, hsub]
  push_cast
  ring

/-- Euler characteristic of `Δ_{2, k}`: `χ(Δ_{2, k}) = k(3 - k)`. -/
theorem eulerChar_chessboardComplex_two_left (k : ℕ) :
    (chessboardComplex 2 k).eulerChar = (k : ℤ) * (3 - k) := by
  rw [eulerChar_chessboardComplex_comm, eulerChar_chessboardComplex_two_right]

/-- Euler characteristic of `Δ_{m, 3}`: `χ(Δ_{m, 3}) = m(m - 2)(m - 4)`. -/
theorem eulerChar_chessboardComplex_three_right (m : ℕ) :
    (chessboardComplex m 3).eulerChar = (m : ℤ) * (m - 2) * (m - 4) := by
  have hd : ∀ σ ∈ chessboardComplex m 3, σ.card ≤ 3 := fun σ hσ ↦
    card_le_right_of_mem_chessboardComplex hσ
  rw [(chessboardComplex m 3).eulerChar_eq_sum_faceCount (finite_faces_chessboardComplex m 3) hd,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : (chessboardComplex m 3).faceCount 0 = 3 * m := by
    rw [faceCount_chessboardComplex_zero]; ring
  have hf1 : (chessboardComplex m 3).faceCount 1 = 3 * (m * (m - 1)) := by
    rw [faceCount_chessboardComplex]
    have hc : Nat.choose 3 2 = 3 := by decide
    have hfac : Nat.factorial 2 = 2 := by decide
    rw [show 1 + 1 = 2 from rfl, hc, hfac, Nat.choose_two_right]
    have h2 : (m * (m - 1) / 2) * 2 = m * (m - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
    omega
  have hf2 : (chessboardComplex m 3).faceCount 2 = m * (m - 1) * (m - 2) := by
    rw [faceCount_chessboardComplex]
    have hc : Nat.choose 3 3 = 1 := by decide
    rw [show 2 + 1 = 3 from rfl, hc, mul_one, mul_comm,
      ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  rw [hf0, hf1, hf2]
  have hm1 : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    cases m with
    | zero => simp
    | succ n => push_cast; ring
  have hm2 : ((m * (m - 1) * (m - 2) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
    rcases m with _ | _ | n
    · simp
    · simp
    · push_cast; ring
  simp only [pow_zero, one_mul, pow_one, neg_mul, show (-1 : ℤ) ^ 2 = 1 by decide, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [show (m : ℤ) * (↑(m - 1) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) by exact_mod_cast hm1]
  rw [show (m : ℤ) * ((m : ℤ) - 1) * (↑(m - 2) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) by
    have h' : (m : ℤ) * (↑(m - 1) : ℤ) * (↑(m - 2) : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by exact_mod_cast hm2
    rwa [show (m : ℤ) * (↑(m - 1) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) by exact_mod_cast hm1] at h']
  ring

/-- Euler characteristic of `Δ_{3, k}`: `χ(Δ_{3, k}) = k(k - 2)(k - 4)`. -/
theorem eulerChar_chessboardComplex_three_left (k : ℕ) :
    (chessboardComplex 3 k).eulerChar = (k : ℤ) * (k - 2) * (k - 4) := by
  rw [eulerChar_chessboardComplex_comm, eulerChar_chessboardComplex_three_right]

/-- Helper: in `Fin n` with `3 ≤ n`, given `a, b : Fin n`, there exists `c : Fin n` distinct from
both `a` and `b`. -/
private lemma exists_ne_two {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hcard : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_le_two.trans_lt (by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

/-- Helper: in `Fin n` with `2 ≤ n`, given `a : Fin n`, there exists `b : Fin n` with `b ≠ a`. -/
private lemma exists_ne_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, b ≠ a := by
  have hcard : ({a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨b, Finset.notMem_singleton.mp hb⟩

/-- The `1`-skeleton of `chessboardComplex m k` is connected whenever `2 ≤ m`, `2 ≤ k`, and
`5 ≤ m + k` (equivalently `m ≥ 2, k ≥ 2, (m, k) ≠ (2, 2)`). -/
theorem oneSkeleton_chessboardComplex_connected {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hmk : 5 ≤ m + k) : (chessboardComplex m k).oneSkeleton.Connected := by
  rw [oneSkeleton_chessboardComplex]
  have : Nonempty (Fin m × Fin k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases h1 : u.1 = v.1
  · by_cases h2 : u.2 = v.2
    · exact (Prod.ext h1 h2) ▸ SimpleGraph.Reachable.refl u
    · by_cases hk3 : 3 ≤ k
      · obtain ⟨i, hi⟩ := exists_ne_one hm u.1
        obtain ⟨j, hj1, hj2⟩ := exists_ne_two hk3 u.2 v.2
        exact (SimpleGraph.Adj.reachable ⟨hi.symm, hj1.symm⟩ :
          (chessboardGraph m k).Reachable u (i, j)).trans
          (SimpleGraph.Adj.reachable ⟨h1 ▸ hi, hj2⟩)
      · have hm3 : 3 ≤ m := by omega
        obtain ⟨i1, hi1⟩ := exists_ne_one hm u.1
        obtain ⟨i2, hi2a, hi2b⟩ := exists_ne_two hm3 u.1 i1
        exact (SimpleGraph.Adj.reachable ⟨hi1.symm, h2⟩ :
          (chessboardGraph m k).Reachable u (i1, v.2)).trans
          ((SimpleGraph.Adj.reachable ⟨hi2b.symm, Ne.symm h2⟩ :
            (chessboardGraph m k).Reachable (i1, v.2) (i2, u.2)).trans
            (SimpleGraph.Adj.reachable ⟨h1 ▸ hi2a, h2⟩))
  · by_cases h2 : u.2 = v.2
    · by_cases hm3 : 3 ≤ m
      · obtain ⟨i, hi1, hi2⟩ := exists_ne_two hm3 u.1 v.1
        obtain ⟨j, hj⟩ := exists_ne_one hk u.2
        exact (SimpleGraph.Adj.reachable ⟨hi1.symm, hj.symm⟩ :
          (chessboardGraph m k).Reachable u (i, j)).trans
          (SimpleGraph.Adj.reachable ⟨hi2, h2 ▸ hj⟩)
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨j1, hj1⟩ := exists_ne_one hk u.2
        obtain ⟨j2, hj2a, hj2b⟩ := exists_ne_two hk3 u.2 j1
        exact (SimpleGraph.Adj.reachable ⟨h1, hj1.symm⟩ :
          (chessboardGraph m k).Reachable u (v.1, j1)).trans
          ((SimpleGraph.Adj.reachable ⟨Ne.symm h1, hj2b.symm⟩ :
            (chessboardGraph m k).Reachable (v.1, j1) (u.1, j2)).trans
            (SimpleGraph.Adj.reachable ⟨h1, h2 ▸ hj2a⟩))
    · exact SimpleGraph.Adj.reachable ⟨h1, h2⟩

/-- **Path-connectedness of chessboard complexes.** The geometric realization
`Realization (chessboardComplex m k)` is path-connected whenever `2 ≤ m`, `2 ≤ k`, and
`5 ≤ m + k`. -/
theorem pathConnectedSpace_realization_chessboardComplex {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hmk : 5 ≤ m + k) : PathConnectedSpace (Realization (chessboardComplex m k)) :=
  pathConnectedSpace_realization_of_oneSkeleton_connected
    (oneSkeleton_chessboardComplex_connected hm hk hmk)

/-- Sharpness witness: the `2 × 2` chessboard complex `Δ_{2, 2}` has disconnected `1`-skeleton
(two disjoint edges `{(0,0), (1,1)}` and `{(0,1), (1,0)}`). -/
theorem not_connected_oneSkeleton_chessboardComplex_two_two :
    ¬ (chessboardComplex 2 2).oneSkeleton.Connected := by
  rw [oneSkeleton_chessboardComplex]
  intro hconn
  obtain ⟨p⟩ := hconn ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))
  have hinv : ∀ {u v : Fin 2 × Fin 2}, (chessboardGraph 2 2).Walk u v →
      (u.1 = u.2 ↔ v.1 = v.2) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hab : a.1 = a.2 ↔ b.1 = b.2 := by
        obtain ⟨h1, h2⟩ := hadj
        fin_cases a <;> fin_cases b <;> simp_all
      exact hab.trans ih
  have := (hinv p).mp rfl
  simp at this

end FaceCountsAndConnectedness

/-! ### 4. Closed-star covers, star-cover subcomplexes, and regular neighborhoods -/

section StarsAndCover

/-- The vertex set of the closed star of `(i, j₀)` in `chessboardComplex m k`: `(i, j₀)` together
with every square whose row differs from `i` and whose column differs from `j₀`. -/
def chessboardStarVerts (m k : ℕ) (j₀ : Fin k) (i : Fin m) : Set (Fin m × Fin k) :=
  {v | v = (i, j₀) ∨ (v.1 ≠ i ∧ v.2 ≠ j₀)}

/-- Definitional equation for `AbstractSimplicialComplex.chessboardStarVerts`. -/
theorem chessboardStarVerts_def (m k : ℕ) (j₀ : Fin k) (i : Fin m) :
    chessboardStarVerts m k j₀ i = {v | v = (i, j₀) ∨ (v.1 ≠ i ∧ v.2 ≠ j₀)} := by rfl

@[simp, grind =]
theorem mem_chessboardStarVerts_iff {m k : ℕ} {j₀ : Fin k} {i : Fin m} {v : Fin m × Fin k} :
    v ∈ chessboardStarVerts m k j₀ i ↔ v = (i, j₀) ∨ (v.1 ≠ i ∧ v.2 ≠ j₀) := Iff.rfl

/-- The apex `(i, j₀)` belongs to `chessboardStarVerts m k j₀ i`. -/
theorem self_mem_chessboardStarVerts (m k : ℕ) (j₀ : Fin k) (i : Fin m) :
    (i, j₀) ∈ chessboardStarVerts m k j₀ i := Or.inl rfl

/-- The full subcomplex of `chessboardComplex m k` on `chessboardStarVerts m k j₀ i` is a cone
with apex `(i, j₀)`. -/
theorem isCone_restrict_chessboardStarVerts (m k : ℕ) (j₀ : Fin k) (i : Fin m) :
    IsCone ((chessboardComplex m k).restrict
      (chessboardStarVerts m k j₀ i)).toPreAbstractSimplicialComplex
      ⟨(i, j₀), self_mem_chessboardStarVerts m k j₀ i⟩ := by
  classical
  refine ⟨((chessboardComplex m k).restrict _).singleton_mem _, fun σ hσ ↦ ?_⟩
  rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff] at hσ ⊢
  rw [finset_image_congr_decEq _ inferInstance] at hσ ⊢
  rw [Finset.image_insert, mem_chessboardComplex_iff]
  rw [mem_chessboardComplex_iff] at hσ
  refine ⟨Finset.insert_nonempty _ _, fun a ha b hb hab ↦ ?_⟩
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
    exact (w.property.resolve_left hab.symm).imp Ne.symm Ne.symm
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
    exact w.property.resolve_left hab
  · exact hσ.2 a ha b hb hab

/-- The geometric realization of the closed star of `(i, j₀)` in `chessboardComplex m k` is
contractible. -/
theorem contractibleSpace_realization_restrict_chessboardStarVerts (m k : ℕ) (j₀ : Fin k)
    (i : Fin m) :
    ContractibleSpace (Realization
      ((chessboardComplex m k).restrict (chessboardStarVerts m k j₀ i))) := by
  classical
  exact contractibleSpace_realization_of_isCone (isCone_restrict_chessboardStarVerts m k j₀ i)

/-- Every face `σ ∈ chessboardComplex m k` of cardinality `σ.card ≤ d` (with `d < m`) is
contained in `chessboardStarVerts m k j₀ i` for some row `i : Fin m`. In particular, for
`5 ≤ m`, the closed stars of column `j₀` cover the entire `3`-skeleton (`σ.card ≤ 4`). -/
theorem exists_subset_chessboardStarVerts_of_card_le {m k d : ℕ} (hdm : d < m) (j₀ : Fin k)
    {σ : Finset (Fin m × Fin k)} (hσ : σ ∈ chessboardComplex m k) (hcard : σ.card ≤ d) :
    ∃ i : Fin m, (σ : Set (Fin m × Fin k)) ⊆ chessboardStarVerts m k j₀ i := by
  by_cases hj : ∃ v ∈ σ, v.2 = j₀
  · obtain ⟨v, hv, hvj⟩ := hj
    refine ⟨v.1, fun w hw ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact Or.inl (Prod.ext rfl hvj)
    · have ⟨h1, h2⟩ := (mem_chessboardComplex_iff.mp hσ).2 w hw v hv hwv
      exact Or.inr ⟨h1, hvj ▸ h2⟩
  · push Not at hj
    have hlt : (σ.image Prod.fst).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt (hcard.trans_lt hdm)
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨i, fun w hw ↦ Or.inr ⟨fun hw1 ↦ hi (Finset.mem_image.mpr ⟨w, hw, hw1⟩), hj w hw⟩⟩

/-- For any set `s : Finset (Fin m)` of at least two rows, the intersection of the corresponding
closed-star vertex sets equals `{v | v.1 ∉ s ∧ v.2 ≠ j₀}`. -/
theorem biInter_chessboardStarVerts_eq {m k : ℕ} (j₀ : Fin k) {s : Finset (Fin m)}
    (hs : 2 ≤ s.card) :
    (⋂ i ∈ s, chessboardStarVerts m k j₀ i) = {v : Fin m × Fin k | v.1 ∉ s ∧ v.2 ≠ j₀} := by
  ext v
  simp only [Set.mem_iInter, mem_chessboardStarVerts_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hvj : v.2 ≠ j₀ := by
      rcases hv a ha with rfl | ⟨_, hj⟩
      · rcases hv b hb with h' | ⟨_, hj⟩
        · exact absurd (congrArg Prod.fst h') hab
        · exact hj
      · exact hj
    refine ⟨fun hmem ↦ ?_, hvj⟩
    rcases hv v.1 hmem with h' | ⟨h1, _⟩
    · exact hvj (congrArg Prod.snd h')
    · exact h1 rfl
  · rintro ⟨h1, h2⟩ i hi
    exact Or.inr ⟨fun hvi ↦ h1 (hvi ▸ hi), h2⟩

/-- Explicit bijection between `⋂ i ∈ s, chessboardStarVerts m k j₀ i` (for `2 ≤ s.card`) and
`Fin (m - s.card) × Fin (k - 1)`. -/
def chessboardStarInterEquiv {m k : ℕ} (j₀ : Fin k) {s : Finset (Fin m)} (hs : 2 ≤ s.card) :
    ↥(⋂ i ∈ s, chessboardStarVerts m k j₀ i) ≃ Fin (m - s.card) × Fin (k - 1) := by
  have hrow_card : Fintype.card {a : Fin m // a ∉ s} = m - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcol_card : Fintype.card {b : Fin k // b ≠ j₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eRow : {a : Fin m // a ∉ s} ≃ Fin (m - s.card) := Fintype.equivFinOfCardEq hrow_card
  let eCol : {b : Fin k // b ≠ j₀} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcol_card
  let eSplit : ↥(⋂ i ∈ s, chessboardStarVerts m k j₀ i) ≃
      {a : Fin m // a ∉ s} × {b : Fin k // b ≠ j₀} :=
    { toFun := fun v ↦
        have hv : v.val.1 ∉ s ∧ v.val.2 ≠ j₀ :=
          (Set.ext_iff.mp (biInter_chessboardStarVerts_eq j₀ hs) v.val).mp v.property
        (⟨v.val.1, hv.1⟩, ⟨v.val.2, hv.2⟩)
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), by
        rw [biInter_chessboardStarVerts_eq j₀ hs]; exact ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  exact eSplit.trans (Equiv.prodCongr eRow eCol)

/-- Relabeling the intersection of `s.card ≥ 2` closed stars along `chessboardStarInterEquiv`
produces `chessboardComplex (m - s.card) (k - 1)`. -/
theorem relabelEquiv_restrict_biInter_chessboardStarVerts {m k : ℕ} (j₀ : Fin k)
    {s : Finset (Fin m)} (hs : 2 ≤ s.card) :
    ((chessboardComplex m k).restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i)).relabelEquiv
        (chessboardStarInterEquiv j₀ hs) =
      chessboardComplex (m - s.card) (k - 1) := by
  classical
  have hfst : ∀ x y : ↥(⋂ i ∈ s, chessboardStarVerts m k j₀ i),
      (chessboardStarInterEquiv j₀ hs x).1 = (chessboardStarInterEquiv j₀ hs y).1 ↔
        x.val.1 = y.val.1 := fun x y ↦ by
    simp only [chessboardStarInterEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  have hsnd : ∀ x y : ↥(⋂ i ∈ s, chessboardStarVerts m k j₀ i),
      (chessboardStarInterEquiv j₀ hs x).2 = (chessboardStarInterEquiv j₀ hs y).2 ↔
        x.val.2 = y.val.2 := fun x y ↦ by
    simp only [chessboardStarInterEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_snd, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  apply SetLike.ext
  intro τ
  rw [mem_relabelEquiv_iff, mem_restrict_iff, finset_image_congr_decEq _ inferInstance,
    mem_chessboardComplex_iff, mem_chessboardComplex_iff]
  refine and_congr (by simp [Finset.image_nonempty]) ?_
  let e := chessboardStarInterEquiv j₀ hs
  constructor
  · intro h a ha b hb hab
    have ha' : (e.symm a).val ∈ (τ.map e.symm.toEmbedding).image Subtype.val :=
      Finset.mem_image.mpr ⟨e.symm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
    have hb' : (e.symm b).val ∈ (τ.map e.symm.toEmbedding).image Subtype.val :=
      Finset.mem_image.mpr ⟨e.symm b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩
    have hne : (e.symm a).val ≠ (e.symm b).val := fun h' ↦ hab (e.symm.injective (Subtype.ext h'))
    have ⟨h1, h2⟩ := h _ ha' _ hb' hne
    exact ⟨fun heq ↦ h1 ((hfst (e.symm a) (e.symm b)).mp (by simpa [e] using heq)),
      fun heq ↦ h2 ((hsnd (e.symm a) (e.symm b)).mp (by simpa [e] using heq))⟩
  · intro h a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hy
    have hne : a' ≠ b' := fun h' ↦ hab (by rw [h'])
    have ⟨h1, h2⟩ := h a' ha' b' hb' hne
    exact ⟨fun heq ↦ h1 (by simpa [e] using (hfst (e.symm a') (e.symm b')).mpr heq),
      fun heq ↦ h2 (by simpa [e] using (hsnd (e.symm a') (e.symm b')).mpr heq)⟩

/-- **Star intersection homeomorphism.** For any set `s : Finset (Fin m)` of `s.card ≥ 2` rows,
the geometric realization of the intersection of the closed stars of `(i, j₀)` (`i ∈ s`) is
homeomorphic to `Realization (chessboardComplex (m - s.card) (k - 1))`. -/
def chessboardStarInterHomeomorph {m k : ℕ} (j₀ : Fin k) {s : Finset (Fin m)}
    (hs : 2 ≤ s.card) :
    Realization ((chessboardComplex m k).restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i)) ≃ₜ
      Realization (chessboardComplex (m - s.card) (k - 1)) :=
  (((chessboardComplex m k).restrict _).relabelEquivHomeomorph
    (chessboardStarInterEquiv j₀ hs)).trans
    (realizationHomeomorphOfEq (relabelEquiv_restrict_biInter_chessboardStarVerts j₀ hs))

/-- The subcomplex of `chessboardComplex m k` (`2 ≤ m`) consisting of all faces contained in at
least one closed star `chessboardStarVerts m k j₀ i`. -/
def chessboardStarCoverSubcomplex (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) :
    AbstractSimplicialComplex (Fin m × Fin k) where
  faces := {σ | σ ∈ chessboardComplex m k ∧
    ∃ i : Fin m, (σ : Set (Fin m × Fin k)) ⊆ chessboardStarVerts m k j₀ i}
  isRelLowerSet_faces := by
    intro σ ⟨hσ, i, hi⟩
    refine ⟨(chessboardComplex m k).isRelLowerSet_faces.prop_of_mem hσ, fun τ hτσ hτ ↦ ?_⟩
    exact ⟨(chessboardComplex m k).isRelLowerSet_faces.mem_of_le hσ hτσ hτ,
      i, (Finset.coe_subset.mpr hτσ).trans hi⟩
  singleton_mem v := by
    refine ⟨singleton_mem_chessboardComplex m k v, ?_⟩
    by_cases hv : v.2 = j₀
    · refine ⟨v.1, fun w hw ↦ ?_⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw; exact Or.inl (Prod.ext rfl hv)
    · obtain ⟨i, hi⟩ := exists_ne_one hm v.1
      refine ⟨i, fun w hw ↦ ?_⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      exact Or.inr ⟨hw ▸ hi.symm, hw ▸ hv⟩

/-- Definitional equation for `AbstractSimplicialComplex.chessboardStarCoverSubcomplex`. -/
theorem chessboardStarCoverSubcomplex_def (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) :
    (chessboardStarCoverSubcomplex m k hm j₀).faces =
      {σ | σ ∈ chessboardComplex m k ∧
        ∃ i : Fin m, (σ : Set (Fin m × Fin k)) ⊆ chessboardStarVerts m k j₀ i} := by rfl

@[simp]
theorem mem_chessboardStarCoverSubcomplex_iff {m k : ℕ} {hm : 2 ≤ m} {j₀ : Fin k}
    {σ : Finset (Fin m × Fin k)} :
    σ ∈ chessboardStarCoverSubcomplex m k hm j₀ ↔
      σ ∈ chessboardComplex m k ∧
        ∃ i : Fin m, (σ : Set (Fin m × Fin k)) ⊆ chessboardStarVerts m k j₀ i := Iff.rfl

/-- `chessboardStarCoverSubcomplex` is a subcomplex of `chessboardComplex m k`. -/
theorem chessboardStarCoverSubcomplex_le (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) :
    chessboardStarCoverSubcomplex m k hm j₀ ≤ chessboardComplex m k :=
  fun _ hσ ↦ hσ.1

/-- Whenever `d + 1 < m`, `chessboardStarCoverSubcomplex m k hm j₀` has the exact same
`d`-skeleton as `chessboardComplex m k`. In particular, for `5 ≤ m` they share the same
`3`-skeleton. -/
theorem skeleton_chessboardStarCoverSubcomplex_eq {m k d : ℕ} (hm : 2 ≤ m) (hdm : d + 1 < m)
    (j₀ : Fin k) :
    (chessboardStarCoverSubcomplex m k hm j₀).skeleton d = (chessboardComplex m k).skeleton d := by
  apply SetLike.ext
  intro σ
  simp only [mem_skeleton, mem_chessboardStarCoverSubcomplex_iff]
  exact ⟨fun ⟨⟨hσ, _⟩, hc⟩ ↦ ⟨hσ, hc⟩,
    fun ⟨hσ, hc⟩ ↦ ⟨⟨hσ, exists_subset_chessboardStarVerts_of_card_le hdm j₀ hσ hc⟩, hc⟩⟩

/-- On any vertex set `W` contained in some `chessboardStarVerts m k j₀ i`, restricting
`chessboardStarCoverSubcomplex` gives the exact same full subcomplex as restricting
`chessboardComplex m k`. -/
theorem restrict_chessboardStarCoverSubcomplex_eq {m k : ℕ} (hm : 2 ≤ m) (j₀ : Fin k)
    {W : Set (Fin m × Fin k)} {i : Fin m} (hW : W ⊆ chessboardStarVerts m k j₀ i) :
    (chessboardStarCoverSubcomplex m k hm j₀).restrict W = (chessboardComplex m k).restrict W := by
  apply SetLike.ext
  intro σ
  simp only [mem_restrict_iff, mem_chessboardStarCoverSubcomplex_iff]
  rw [finset_image_congr_decEq _ inferInstance]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, i, ?_⟩⟩
  rintro v hv
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact hW w.property

/-- The argmax regular open neighborhoods of the closed stars `chessboardStarVerts m k j₀ i` cover
the entire realization of `chessboardStarCoverSubcomplex m k hm j₀`. -/
theorem iUnion_argmaxOpenNhds_chessboardStarVerts_eq_univ (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) :
    (⋃ i : Fin m, (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)) = Set.univ :=
  iUnion_argmaxOpenNhds_eq_univ _ _ fun _ hσ ↦ hσ.2

/-- Each argmax regular open neighborhood `U_i = argmaxOpenNhds (chessboardStarVerts m k j₀ i)`
inside `Realization (chessboardStarCoverSubcomplex m k hm j₀)` is contractible. -/
theorem contractibleSpace_argmaxOpenNhds_chessboardStarVerts (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k)
    (i : Fin m) :
    ContractibleSpace ↥((chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)) := by
  let L := chessboardStarCoverSubcomplex m k hm j₀
  have hsub : L.restrict (chessboardStarVerts m k j₀ i) =
      (chessboardComplex m k).restrict (chessboardStarVerts m k j₀ i) :=
    restrict_chessboardStarCoverSubcomplex_eq hm j₀ Subset.rfl
  have e : ContinuousMap.HomotopyEquiv ↥(L.argmaxOpenNhds (chessboardStarVerts m k j₀ i))
      (Realization ((chessboardComplex m k).restrict (chessboardStarVerts m k j₀ i))) :=
    (L.argmaxOpenNhdsHomotopyEquiv (chessboardStarVerts m k j₀ i)).trans
      (realizationHomeomorphOfEq hsub).toHomotopyEquiv
  have hcont : ContractibleSpace
      (Realization ((chessboardComplex m k).restrict (chessboardStarVerts m k j₀ i))) :=
    contractibleSpace_realization_restrict_chessboardStarVerts m k j₀ i
  exact e.contractibleSpace_iff.mpr hcont

/-- For any finite set `s : Finset (Fin m)` with `2 ≤ s.card`, the intersection of the argmax
regular open neighborhoods of `chessboardStarVerts m k j₀ i` (`i ∈ s`) inside
`Realization (chessboardStarCoverSubcomplex m k hm j₀)` is homotopy equivalent to
`Realization (chessboardComplex (m - s.card) (k - 1))`. -/
def biInterArgmaxOpenNhdsChessboardStarVertsHomotopyEquiv {m k : ℕ} (hm : 2 ≤ m) (j₀ : Fin k)
    {s : Finset (Fin m)} (hs : 2 ≤ s.card) :
    ContinuousMap.HomotopyEquiv
      ↥(⋂ i ∈ s, (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
        (chessboardStarVerts m k j₀ i))
      (Realization (chessboardComplex (m - s.card) (k - 1))) := by
  let L := chessboardStarCoverSubcomplex m k hm j₀
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ : Fin m := hne.choose
  have hi₀ : i₀ ∈ s := hne.choose_spec
  have hsub_W : (⋂ i ∈ s, chessboardStarVerts m k j₀ i) ⊆ chessboardStarVerts m k j₀ i₀ :=
    Set.biInter_subset_of_mem hi₀
  have hsub : L.restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i) =
      (chessboardComplex m k).restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i) :=
    restrict_chessboardStarCoverSubcomplex_eq hm j₀ hsub_W
  have hinter : (⋂ i ∈ s, L.argmaxOpenNhds (chessboardStarVerts m k j₀ i)) =
      L.argmaxOpenNhds (⋂ i ∈ s, chessboardStarVerts m k j₀ i) :=
    L.argmaxOpenNhds_biInter_finset s (chessboardStarVerts m k j₀)
  exact (Homeomorph.setCongr hinter).toHomotopyEquiv.trans
    ((L.argmaxOpenNhdsHomotopyEquiv _).trans
      ((realizationHomeomorphOfEq hsub).trans
        (chessboardStarInterHomeomorph j₀ hs)).toHomotopyEquiv)

/-- Path-connectedness of `s`-fold intersections (`2 ≤ s.card`) of the argmax star open cover
whenever `2 ≤ m - s.card`, `2 ≤ k - 1`, and `5 ≤ (m - s.card) + (k - 1)`. In particular, for
`5 ≤ m` and `4 ≤ k`, all `2`-fold and `3`-fold intersections are path-connected. -/
theorem isPathConnected_biInter_argmaxOpenNhds_chessboardStarVerts {m k : ℕ} (hm : 2 ≤ m)
    (j₀ : Fin k) {s : Finset (Fin m)} (hs : 2 ≤ s.card)
    (hm' : 2 ≤ m - s.card) (hk' : 2 ≤ k - 1) (hmk' : 5 ≤ (m - s.card) + (k - 1)) :
    IsPathConnected (⋂ i ∈ s, (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)) := by
  let L := chessboardStarCoverSubcomplex m k hm j₀
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  change IsPathConnected (⋂ i ∈ s, L.argmaxOpenNhds (chessboardStarVerts m k j₀ i))
  have hsub : L.restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i) =
      (chessboardComplex m k).restrict (⋂ i ∈ s, chessboardStarVerts m k j₀ i) :=
    restrict_chessboardStarCoverSubcomplex_eq hm j₀ (Set.biInter_subset_of_mem hi₀)
  rw [L.argmaxOpenNhds_biInter_finset s (chessboardStarVerts m k j₀),
    L.isPathConnected_argmaxOpenNhds_iff, hsub]
  have hpc : PathConnectedSpace (Realization (chessboardComplex (m - s.card) (k - 1))) :=
    pathConnectedSpace_realization_chessboardComplex hm' hk' hmk'
  exact (chessboardStarInterHomeomorph j₀ hs).symm.surjective.pathConnectedSpace
    (chessboardStarInterHomeomorph j₀ hs).symm.continuous

/-- Nonemptiness of `s`-fold intersections (`2 ≤ s.card`) of the argmax star open cover whenever
`s.card < m` and `2 ≤ k`. In particular, for `5 ≤ m` and `4 ≤ k`, every `4`-fold intersection is
nonempty. -/
theorem nonempty_biInter_argmaxOpenNhds_chessboardStarVerts {m k : ℕ} (hm : 2 ≤ m) (j₀ : Fin k)
    {s : Finset (Fin m)} (hs : 2 ≤ s.card) (hsm : s.card < m) (hk : 2 ≤ k) :
    (⋂ i ∈ s, (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)).Nonempty := by
  let L := chessboardStarCoverSubcomplex m k hm j₀
  change (⋂ i ∈ s, L.argmaxOpenNhds (chessboardStarVerts m k j₀ i)).Nonempty
  rw [L.argmaxOpenNhds_biInter_finset s (chessboardStarVerts m k j₀),
    L.argmaxOpenNhds_nonempty_iff_nonempty, biInter_chessboardStarVerts_eq j₀ hs]
  have hlt : s.card < (Finset.univ : Finset (Fin m)).card := by
    rwa [Finset.card_univ, Fintype.card_fin]
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, hc⟩ := exists_ne_one hk j₀
  exact ⟨(r, c), hr, hc⟩

end StarsAndCover

end AbstractSimplicialComplex
