module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ambient Unit-Distance Graphs, Realizability, and Extremal Edge Counts

This module develops the foundational metric, functorial, product, chromatic, and extremal theory
of unit-distance graph embeddings and finite point-set unit-distance counts on general metric
spaces, normed additive commutative groups, and Euclidean spaces (`EuclideanSpace ℝ (Fin m)`):

1. **Ambient unit-distance graphs and weak/strict realizability**: `SimpleGraph.unitDistGraph`,
   `SimpleGraph.StrictUnitDistEmbedding`, `SimpleGraph.IsUnitDistRealizable`, and
   `SimpleGraph.IsStrictUnitDistRealizable`, extending `SimpleGraph.UnitDistEmbedding`.
2. **Copy/embedding correspondences, functoriality, products, and chromatic monotonicity**:
   `SimpleGraph.UnitDistEmbedding.equivCopy`,
   `SimpleGraph.StrictUnitDistEmbedding.equivEmbedding`,
   `SimpleGraph.isUnitDistRealizable_iff_isContained`, metric isometry pushforwards
   (`Isometry.unitDistGraphEmbedding`, `SimpleGraph.UnitDistEmbedding.mapIsometry`,
   `SimpleGraph.StrictUnitDistEmbedding.mapIsometry`), orthogonal `L²` Cartesian box products
   (`SimpleGraph.UnitDistEmbedding.boxProd`), normed-space prism translations
   (`SimpleGraph.UnitDistEmbedding.prism`), and chromatic monotonicity
   (`SimpleGraph.UnitDistEmbedding.chromaticNumber_le`,
   `SimpleGraph.IsUnitDistRealizable.chromaticNumber_le`).
3. **Finite point-set unit-distance counts and extremal unit-distance functions**:
   `SimpleGraph.unitDistCount`, `SimpleGraph.maxUnitDistances`,
   `SimpleGraph.euclideanMaxUnitDistances`, and `SimpleGraph.planarMaxUnitDistances`.
4. **Double counting, subgraph/point-set equivalence, monotonicity, and 1D exact formulas**:
   `SimpleGraph.two_mul_unitDistCount_eq_sum`, `SimpleGraph.maxUnitDistances_le_iff`,
   `SimpleGraph.exists_finset_card_eq_unitDistCount_eq`,
   `SimpleGraph.euclideanZeroPad`, `SimpleGraph.euclideanMaxUnitDistances_mono_dim`,
   `SimpleGraph.maxUnitDistances_mono`, `SimpleGraph.maxUnitDistances_real_of_pos`,
   `SimpleGraph.euclideanMaxUnitDistances_one_of_pos`,
   `SimpleGraph.chromaticNumber_unitDistGraph_real`, and one-dimensional separation witnesses.

## Main declarations

- `SimpleGraph.unitDistGraph`, `SimpleGraph.StrictUnitDistEmbedding`,
  `SimpleGraph.IsUnitDistRealizable`, `SimpleGraph.IsStrictUnitDistRealizable`
- `SimpleGraph.UnitDistEmbedding.equivCopy`, `SimpleGraph.StrictUnitDistEmbedding.equivEmbedding`,
  `SimpleGraph.isUnitDistRealizable_iff_isContained`
- `Isometry.unitDistGraphEmbedding`, `SimpleGraph.UnitDistEmbedding.mapIsometry`,
  `SimpleGraph.StrictUnitDistEmbedding.mapIsometry`,
  `IsometryEquiv.isUnitDistRealizable_iff`, `IsometryEquiv.isStrictUnitDistRealizable_iff`,
  `SimpleGraph.UnitDistEmbedding.boxProd`, `SimpleGraph.UnitDistEmbedding.prism`,
  `SimpleGraph.UnitDistEmbedding.chromaticNumber_le`,
  `SimpleGraph.IsUnitDistRealizable.chromaticNumber_le`
- `SimpleGraph.unitDistCount`, `SimpleGraph.maxUnitDistances`,
  `SimpleGraph.euclideanMaxUnitDistances`, `SimpleGraph.planarMaxUnitDistances`
- `SimpleGraph.two_mul_unitDistCount_eq_sum`, `SimpleGraph.unitDistCount_le_choose_two`,
  `SimpleGraph.natCard_edgeSet_le_maxUnitDistances`,
  `SimpleGraph.card_edgeFinset_le_maxUnitDistances`,
  `SimpleGraph.maxUnitDistances_le_of_forall`, `SimpleGraph.maxUnitDistances_le_iff`,
  `SimpleGraph.exists_finset_card_eq_unitDistCount_eq`,
  `SimpleGraph.exists_strictUnitDistRealizable_natCard_edgeSet_eq`
- `IsometryEquiv.maxUnitDistances_eq`, `SimpleGraph.euclideanZeroPad`,
  `SimpleGraph.euclideanMaxUnitDistances_mono_dim`,
  `SimpleGraph.maxUnitDistances_le_succ_of_exists_finset`, `SimpleGraph.maxUnitDistances_mono`
- `SimpleGraph.unitDistCount_real_le`, `SimpleGraph.maxUnitDistances_real_of_pos`,
  `SimpleGraph.euclideanMaxUnitDistances_one_of_pos`,
  `SimpleGraph.chromaticNumber_unitDistGraph_real`,
  `SimpleGraph.exists_isStrictUnitDistRealizable_and_not_isUnitDistRealizable_real`

## Source correspondence

- `subsec:sud-foundations`: foundational definitions and structural propositions for ambient
  unit-distance graphs, realizability, and extremal unit-distance counts.
- `def:sud-unit-dist-realizable`: `SimpleGraph.unitDistGraph`, `SimpleGraph.unitDistGraph_def`,
  `SimpleGraph.unitDistGraph_adj`, `SimpleGraph.UnitDistEmbedding`,
  `SimpleGraph.StrictUnitDistEmbedding`, `SimpleGraph.StrictUnitDistEmbedding.toUnitDistEmbedding`,
  `SimpleGraph.StrictUnitDistEmbedding.bot`, `SimpleGraph.StrictUnitDistEmbedding.subsingleton`,
  `SimpleGraph.IsUnitDistRealizable`, `SimpleGraph.isUnitDistRealizable_def`,
  `SimpleGraph.isUnitDistRealizable_iff`, `SimpleGraph.IsStrictUnitDistRealizable`,
  `SimpleGraph.isStrictUnitDistRealizable_def`, `SimpleGraph.isStrictUnitDistRealizable_iff`,
  `SimpleGraph.IsStrictUnitDistRealizable.isUnitDistRealizable`.
- `prop:sud-embedding-properties`: `SimpleGraph.UnitDistEmbedding.equivCopy`,
  `SimpleGraph.StrictUnitDistEmbedding.equivEmbedding`,
  `SimpleGraph.isUnitDistRealizable_iff_isContained`,
  `SimpleGraph.IsUnitDistRealizable.of_copy`, `SimpleGraph.IsUnitDistRealizable.mono`,
  `SimpleGraph.Iso.isUnitDistRealizable_iff`, `SimpleGraph.StrictUnitDistEmbedding.embed`,
  `SimpleGraph.StrictUnitDistEmbedding.iso`, `SimpleGraph.IsStrictUnitDistRealizable.of_embedding`,
  `SimpleGraph.Iso.isStrictUnitDistRealizable_iff`, `Isometry.unitDistGraphEmbedding`,
  `SimpleGraph.UnitDistEmbedding.mapIsometry`, `SimpleGraph.StrictUnitDistEmbedding.mapIsometry`,
  `SimpleGraph.IsUnitDistRealizable.of_isometry`,
  `SimpleGraph.IsStrictUnitDistRealizable.of_isometry`,
  `IsometryEquiv.isUnitDistRealizable_iff`, `IsometryEquiv.isStrictUnitDistRealizable_iff`,
  `SimpleGraph.UnitDistEmbedding.boxProd`, `SimpleGraph.IsUnitDistRealizable.boxProd`,
  `SimpleGraph.UnitDistEmbedding.prism`, `SimpleGraph.IsUnitDistRealizable.prism`,
  `SimpleGraph.UnitDistEmbedding.toHom`, `SimpleGraph.UnitDistEmbedding.colorable`,
  `SimpleGraph.IsUnitDistRealizable.colorable`,
  `SimpleGraph.UnitDistEmbedding.chromaticNumber_le`,
  `SimpleGraph.IsUnitDistRealizable.chromaticNumber_le`.
- `def:sud-max-unit-distances`: `SimpleGraph.unitDistCount`, `SimpleGraph.unitDistCount_def`,
  `SimpleGraph.unitDistCount_eq_card_edgeFinset`,
  `SimpleGraph.two_mul_unitDistCount_eq_card_filter`,
  `SimpleGraph.maxUnitDistances`, `SimpleGraph.maxUnitDistances_def`,
  `SimpleGraph.euclideanMaxUnitDistances`, `SimpleGraph.euclideanMaxUnitDistances_def`,
  `SimpleGraph.planarMaxUnitDistances`, `SimpleGraph.planarMaxUnitDistances_def`,
  `SimpleGraph.planarMaxUnitDistances_eq_euclideanMaxUnitDistances`.
- `prop:sud-max-unit-basic`: `SimpleGraph.two_mul_unitDistCount_eq_sum`,
  `SimpleGraph.unitDistCount_le_choose_two`, `SimpleGraph.unitDistCount_empty`,
  `SimpleGraph.unitDistCount_singleton`, `SimpleGraph.natCard_edgeSet_le_maxUnitDistances`,
  `SimpleGraph.card_edgeFinset_le_maxUnitDistances`, `SimpleGraph.maxUnitDistances_le_of_forall`,
  `SimpleGraph.maxUnitDistances_le_iff`, `SimpleGraph.unitDistCount_le_maxUnitDistances`,
  `SimpleGraph.unitDistCount_le_maxUnitDistances_of_card_eq`,
  `SimpleGraph.exists_finset_card_eq_unitDistCount_eq`,
  `SimpleGraph.exists_strictUnitDistRealizable_natCard_edgeSet_eq`,
  `SimpleGraph.maxUnitDistances_le_choose_two`, `SimpleGraph.maxUnitDistances_zero`,
  `SimpleGraph.maxUnitDistances_one`, `SimpleGraph.maxUnitDistances_le_of_isometry`,
  `IsometryEquiv.maxUnitDistances_eq`, `SimpleGraph.euclideanZeroPad`,
  `SimpleGraph.euclideanMaxUnitDistances_mono_dim`,
  `SimpleGraph.maxUnitDistances_le_succ_of_exists_finset`, `SimpleGraph.maxUnitDistances_mono`,
  `SimpleGraph.unitDistCount_real_le`, `SimpleGraph.maxUnitDistances_real_zero`,
  `SimpleGraph.maxUnitDistances_real_of_pos`, `SimpleGraph.euclideanMaxUnitDistances_one_zero`,
  `SimpleGraph.euclideanMaxUnitDistances_one_of_pos`,
  `SimpleGraph.colorable_two_unitDistGraph_real`,
  `SimpleGraph.not_colorable_one_unitDistGraph_real`,
  `SimpleGraph.chromaticNumber_unitDistGraph_real`,
  `SimpleGraph.isStrictUnitDistRealizable_pathGraph_real`,
  `SimpleGraph.not_isUnitDistRealizable_top_fin_three_real`,
  `SimpleGraph.exists_isStrictUnitDistRealizable_and_not_isUnitDistRealizable_real`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Ambient unit-distance graphs, strict embeddings, and realizability -/

section AmbientGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {E E' : Type*} [MetricSpace E] [MetricSpace E']

variable (E) in
/-- The ambient unit-distance graph on a metric space `E`, joining `x` and `y` iff their metric
distance equals `1`. -/
def unitDistGraph : SimpleGraph E where
  Adj x y := Dist.dist x y = 1
  symm.symm _ _ h := by rwa [_root_.dist_comm]
  loopless.irrefl _ h := by simp at h

variable (E) in
/-- Definitional expansion of `SimpleGraph.unitDistGraph`. -/
theorem unitDistGraph_def : unitDistGraph E = SimpleGraph.mk (fun x y ↦ Dist.dist x y = 1)
      ⟨fun _ _ h ↦ by rwa [_root_.dist_comm]⟩ ⟨fun _ h ↦ by simp at h⟩ := rfl

/-- Points are adjacent in `SimpleGraph.unitDistGraph E` iff their metric distance equals `1`. -/
@[simp, grind =]
theorem unitDistGraph_adj {x y : E} : (unitDistGraph E).Adj x y ↔ Dist.dist x y = 1 := Iff.rfl

/-- Two unit-distance embeddings of `G` into `E` are equal iff they agree on every vertex. -/
@[ext] theorem UnitDistEmbedding.ext {U₁ U₂ : G.UnitDistEmbedding E}
    (h : ∀ v : V, U₁.p v = U₂.p v) : U₁ = U₂ := by
  cases U₁
  cases U₂
  congr
  exact Function.Embedding.ext h

variable (G E) in
/-- A strict (or faithful) unit-distance embedding of a simple graph `G` into a metric space `E` is
an injective vertex placement under which two vertices are adjacent iff their images lie at
distance `1`. -/
@[ext]
structure StrictUnitDistEmbedding where
  /-- The injective vertex placement into the ambient metric space. -/
  p : V ↪ E
  /-- Two vertices are adjacent in `G` iff their images have metric distance `1`. -/
  adj_iff {u v : V} : G.Adj u v ↔ Dist.dist (p u) (p v) = 1

namespace StrictUnitDistEmbedding

/-- Forget the reverse implication to obtain a weak unit-distance embedding. -/
def toUnitDistEmbedding (U : G.StrictUnitDistEmbedding E) : G.UnitDistEmbedding E where
  p := U.p
  unit_dist ha := U.adj_iff.mp ha

/-- The underlying vertex placement of `U.toUnitDistEmbedding` is `U.p`. -/
@[simp, grind =] theorem toUnitDistEmbedding_p (U : G.StrictUnitDistEmbedding E) :
    U.toUnitDistEmbedding.p = U.p := rfl

/-- An injective map whose distinct pairs avoid unit distance defines a strict unit-distance
embedding of the edgeless graph `⊥`. -/
@[simps] def bot (p : V ↪ E) (hp : ∀ u v : V, Dist.dist (p u) (p v) ≠ 1) :
    (⊥ : SimpleGraph V).StrictUnitDistEmbedding E where
  p := p
  adj_iff {u v} := ⟨False.elim, fun h ↦ absurd h (hp u v)⟩

/-- Any simple graph on a subsingleton vertex type admits a strict unit-distance embedding sending
all vertices to a given point `x : E`. -/
@[simps] def subsingleton (G : SimpleGraph V) [Subsingleton V] (x : E) :
    G.StrictUnitDistEmbedding E where
  p := ⟨fun _ ↦ x, Function.injective_of_subsingleton _⟩
  adj_iff {u v} := by
    obtain rfl : u = v := Subsingleton.elim u v
    simp

/-- Pull back a strict unit-distance embedding along an induced graph embedding `H ↪g G`. -/
@[simps]
def embed (U : G.StrictUnitDistEmbedding E) (f : H ↪g G) : H.StrictUnitDistEmbedding E where
  p := f.toEmbedding.trans U.p
  adj_iff := f.map_adj_iff.symm.trans U.adj_iff

/-- Transfer a strict unit-distance embedding across a graph isomorphism `G ≃g H`. -/
@[simps!] def iso (U : G.StrictUnitDistEmbedding E) (e : G ≃g H) : H.StrictUnitDistEmbedding E :=
  U.embed e.symm.toEmbedding

end StrictUnitDistEmbedding

variable (G E) in
/-- A simple graph `G` is unit-distance realizable in a metric space `E` if it admits at least one
unit-distance embedding into `E`. -/
def IsUnitDistRealizable : Prop := Nonempty (G.UnitDistEmbedding E)

variable (G E) in
/-- Definitional expansion of `SimpleGraph.IsUnitDistRealizable`. -/
theorem isUnitDistRealizable_def :
    G.IsUnitDistRealizable E = Nonempty (G.UnitDistEmbedding E) := rfl

/-- Unfolding equivalence for `SimpleGraph.IsUnitDistRealizable`. -/
@[simp, grind =] theorem isUnitDistRealizable_iff :
    G.IsUnitDistRealizable E ↔ Nonempty (G.UnitDistEmbedding E) := Iff.rfl

variable (G E) in
/-- A simple graph `G` is strictly unit-distance realizable in a metric space `E` if it admits at
least one strict unit-distance embedding into `E`. -/
def IsStrictUnitDistRealizable : Prop := Nonempty (G.StrictUnitDistEmbedding E)

variable (G E) in
/-- Definitional expansion of `SimpleGraph.IsStrictUnitDistRealizable`. -/
theorem isStrictUnitDistRealizable_def :
    G.IsStrictUnitDistRealizable E = Nonempty (G.StrictUnitDistEmbedding E) := rfl

/-- Unfolding equivalence for `SimpleGraph.IsStrictUnitDistRealizable`. -/
@[simp, grind =] theorem isStrictUnitDistRealizable_iff :
    G.IsStrictUnitDistRealizable E ↔ Nonempty (G.StrictUnitDistEmbedding E) := Iff.rfl

/-- Every strictly unit-distance realizable graph is unit-distance realizable. -/
theorem IsStrictUnitDistRealizable.isUnitDistRealizable (h : G.IsStrictUnitDistRealizable E) :
    G.IsUnitDistRealizable E := let ⟨U⟩ := h; ⟨U.toUnitDistEmbedding⟩

/-! ### Copy correspondence, functoriality, box products, and chromatic monotonicity -/

variable (G E) in
/-- Canonical equivalence between unit-distance embeddings of `G` into `E` and copies of `G` in the
ambient unit-distance graph `unitDistGraph E`. -/
def UnitDistEmbedding.equivCopy : G.UnitDistEmbedding E ≃ G.Copy (unitDistGraph E) where
  toFun U := ⟨⟨U.p, fun ha ↦ U.unit_dist ha⟩, U.p.injective⟩
  invFun f := ⟨f.toEmbedding, fun ha ↦ f.toHom.map_adj ha⟩
  left_inv U := by ext v; rfl
  right_inv f := by ext v; rfl

/-- Vertex evaluation of `SimpleGraph.UnitDistEmbedding.equivCopy`. -/
@[simp, grind =]
theorem UnitDistEmbedding.equivCopy_apply_apply (U : G.UnitDistEmbedding E) (v : V) :
    UnitDistEmbedding.equivCopy G E U v = U.p v := rfl

/-- Underlying vertex placement of the inverse of `SimpleGraph.UnitDistEmbedding.equivCopy`. -/
@[simp, grind =] theorem UnitDistEmbedding.equivCopy_symm_apply_p (f : G.Copy (unitDistGraph E)) :
    ((UnitDistEmbedding.equivCopy G E).symm f).p = f.toEmbedding := rfl

variable (G E) in
/-- Canonical equivalence between strict unit-distance embeddings of `G` into `E` and induced graph
embeddings `G ↪g unitDistGraph E`. -/
def StrictUnitDistEmbedding.equivEmbedding :
    G.StrictUnitDistEmbedding E ≃ (G ↪g unitDistGraph E) where
  toFun U := ⟨U.p, U.adj_iff.symm⟩
  invFun f := ⟨f.toEmbedding, f.map_adj_iff.symm⟩
  left_inv U := by ext v; rfl
  right_inv f := by ext v; rfl

/-- Vertex evaluation of `SimpleGraph.StrictUnitDistEmbedding.equivEmbedding`. -/
@[simp, grind =] theorem StrictUnitDistEmbedding.equivEmbedding_apply_apply
    (U : G.StrictUnitDistEmbedding E) (v : V) :
    StrictUnitDistEmbedding.equivEmbedding G E U v = U.p v := rfl

/-- Underlying vertex placement of the inverse of
`SimpleGraph.StrictUnitDistEmbedding.equivEmbedding`. -/
@[simp, grind =]
theorem StrictUnitDistEmbedding.equivEmbedding_symm_apply_p (f : G ↪g unitDistGraph E) :
    ((StrictUnitDistEmbedding.equivEmbedding G E).symm f).p = f.toEmbedding := rfl

/-- Unit-distance realizability of `G` in `E` is equivalent to `G` being contained as a copy in
`unitDistGraph E`. -/
theorem isUnitDistRealizable_iff_isContained : G.IsUnitDistRealizable E ↔ G ⊑ unitDistGraph E :=
  (UnitDistEmbedding.equivCopy G E).nonempty_congr

/-- Pull back unit-distance realizability along a graph copy `H.Copy G`. -/
theorem IsUnitDistRealizable.of_copy (hG : G.IsUnitDistRealizable E) (f : H.Copy G) :
    H.IsUnitDistRealizable E := let ⟨U⟩ := hG; ⟨U.copy f⟩

/-- Unit-distance realizability is monotone downward under spanning subgraphs. -/
theorem IsUnitDistRealizable.mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (hG₂ : G₂.IsUnitDistRealizable E) : G₁.IsUnitDistRealizable E := hG₂.of_copy (.ofLE G₁ G₂ h)

/-- Unit-distance realizability is invariant under graph isomorphism. -/
theorem Iso.isUnitDistRealizable_iff (e : G ≃g H) :
    G.IsUnitDistRealizable E ↔ H.IsUnitDistRealizable E :=
  ⟨fun ⟨U⟩ ↦ ⟨U.iso e⟩, fun ⟨U⟩ ↦ ⟨U.iso e.symm⟩⟩

/-- Pull back strict unit-distance realizability along an induced graph embedding `H ↪g G`. -/
theorem IsStrictUnitDistRealizable.of_embedding (hG : G.IsStrictUnitDistRealizable E)
    (f : H ↪g G) : H.IsStrictUnitDistRealizable E := let ⟨U⟩ := hG; ⟨U.embed f⟩

/-- Strict unit-distance realizability is invariant under graph isomorphism. -/
theorem Iso.isStrictUnitDistRealizable_iff (e : G ≃g H) :
    G.IsStrictUnitDistRealizable E ↔ H.IsStrictUnitDistRealizable E :=
  ⟨fun ⟨U⟩ ↦ ⟨U.iso e⟩, fun ⟨U⟩ ↦ ⟨U.iso e.symm⟩⟩

end AmbientGraph

end SimpleGraph

/-- Any metric isometry `f : E → E'` induces an induced graph embedding between the ambient
unit-distance graphs `unitDistGraph E` and `unitDistGraph E'`. -/
def Isometry.unitDistGraphEmbedding {E E' : Type*} [MetricSpace E] [MetricSpace E']
    {f : E → E'} (hf : Isometry f) :
    SimpleGraph.unitDistGraph E ↪g SimpleGraph.unitDistGraph E' where
  toFun := f
  inj' := hf.injective
  map_rel_iff' {x y} := by simp [hf.dist_eq]

/-- Evaluation of `Isometry.unitDistGraphEmbedding` on a point `x : E`. -/
@[simp, grind =]
theorem Isometry.unitDistGraphEmbedding_apply {E E' : Type*} [MetricSpace E] [MetricSpace E']
    {f : E → E'} (hf : Isometry f) (x : E) :
    hf.unitDistGraphEmbedding x = f x := rfl

namespace SimpleGraph

section IsometryAndBoxProd

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {E E' : Type*} [MetricSpace E] [MetricSpace E']

/-- Push forward a unit-distance embedding along a metric isometry `f : E → E'`. -/
@[simps]
def UnitDistEmbedding.mapIsometry (U : G.UnitDistEmbedding E) {f : E → E'} (hf : Isometry f) :
    G.UnitDistEmbedding E' where
  p := U.p.trans ⟨f, hf.injective⟩
  unit_dist ha := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, hf.dist_eq]
    exact U.unit_dist ha

/-- Push forward a strict unit-distance embedding along a metric isometry `f : E → E'`. -/
@[simps] def StrictUnitDistEmbedding.mapIsometry (U : G.StrictUnitDistEmbedding E) {f : E → E'}
    (hf : Isometry f) : G.StrictUnitDistEmbedding E' where
  p := U.p.trans ⟨f, hf.injective⟩
  adj_iff := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, hf.dist_eq]
    exact U.adj_iff

/-- Push forward unit-distance realizability along a metric isometry. -/
theorem IsUnitDistRealizable.of_isometry (hG : G.IsUnitDistRealizable E) {f : E → E'}
    (hf : Isometry f) : G.IsUnitDistRealizable E' := let ⟨U⟩ := hG; ⟨U.mapIsometry hf⟩

/-- Push forward strict unit-distance realizability along a metric isometry. -/
theorem IsStrictUnitDistRealizable.of_isometry (hG : G.IsStrictUnitDistRealizable E)
    {f : E → E'} (hf : Isometry f) : G.IsStrictUnitDistRealizable E' :=
  let ⟨U⟩ := hG; ⟨U.mapIsometry hf⟩

/-- Orthogonal `L²` product of two unit-distance embeddings, realizing the Cartesian box product
`G □ H` inside `WithLp 2 (E × E')`. -/
@[simps] noncomputable def UnitDistEmbedding.boxProd (U₁ : G.UnitDistEmbedding E)
    (U₂ : H.UnitDistEmbedding E') :
    (G □ H).UnitDistEmbedding (WithLp 2 (E × E')) where
  p := (U₁.p.prodMap U₂.p).trans (WithLp.equiv 2 (E × E')).symm.toEmbedding
  unit_dist {x y} hadj := by
    rw [WithLp.prod_dist_eq_add (by norm_num), ENNReal.toReal_ofNat]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, WithLp.equiv_symm_apply,
      Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    rcases boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rw [U₁.unit_dist h1, h2, _root_.dist_self]
      norm_num
    · rw [U₂.unit_dist h2, h1, _root_.dist_self]
      norm_num

/-- If `G` is unit-distance realizable in `E` and `H` is unit-distance realizable in `E'`, then
`G □ H` is unit-distance realizable in `WithLp 2 (E × E')`. -/
theorem IsUnitDistRealizable.boxProd (hG : G.IsUnitDistRealizable E)
    (hH : H.IsUnitDistRealizable E') :
    (G □ H).IsUnitDistRealizable (WithLp 2 (E × E')) :=
  let ⟨U₁⟩ := hG; let ⟨U₂⟩ := hH; ⟨U₁.boxProd U₂⟩

/-- Underlying graph homomorphism `G →g unitDistGraph E` of a unit-distance embedding. -/
@[simps] def UnitDistEmbedding.toHom (U : G.UnitDistEmbedding E) : G →g unitDistGraph E where
  toFun := U.p
  map_rel' ha := U.unit_dist ha

/-- Pulling back a `k`-coloring of `unitDistGraph E` along a unit-distance embedding colors `G`
with `k` colors. -/
theorem UnitDistEmbedding.colorable {k : ℕ} (U : G.UnitDistEmbedding E)
    (hcol : (unitDistGraph E).Colorable k) : G.Colorable k := hcol.of_hom U.toHom

/-- If `G` is unit-distance realizable in `E` and `unitDistGraph E` is `k`-colorable, then `G` is
`k`-colorable. -/
theorem IsUnitDistRealizable.colorable {k : ℕ} (hG : G.IsUnitDistRealizable E)
    (hcol : (unitDistGraph E).Colorable k) : G.Colorable k := let ⟨U⟩ := hG; U.colorable hcol

/-- Chromatic monotonicity along a unit-distance embedding: `χ(G) ≤ χ(unitDistGraph E)`. -/
theorem UnitDistEmbedding.chromaticNumber_le (U : G.UnitDistEmbedding E) :
    G.chromaticNumber ≤ (unitDistGraph E).chromaticNumber := chromaticNumber_mono_of_hom U.toHom

/-- Chromatic monotonicity for unit-distance realizable graphs: `χ(G) ≤ χ(unitDistGraph E)`. -/
theorem IsUnitDistRealizable.chromaticNumber_le (hG : G.IsUnitDistRealizable E) :
    G.chromaticNumber ≤ (unitDistGraph E).chromaticNumber := let ⟨U⟩ := hG; U.chromaticNumber_le

end IsometryAndBoxProd

end SimpleGraph

namespace IsometryEquiv

/-- Unit-distance realizability is invariant under isometric equivalence of ambient metric
spaces. -/
theorem isUnitDistRealizable_iff {V E E' : Type*} [MetricSpace E] [MetricSpace E']
    {G : SimpleGraph V} (e : E ≃ᵢ E') :
    G.IsUnitDistRealizable E ↔ G.IsUnitDistRealizable E' :=
  ⟨fun h ↦ h.of_isometry e.isometry, fun h ↦ h.of_isometry e.symm.isometry⟩

/-- Strict unit-distance realizability is invariant under isometric equivalence of ambient metric
spaces. -/
theorem isStrictUnitDistRealizable_iff {V E E' : Type*} [MetricSpace E] [MetricSpace E']
    {G : SimpleGraph V} (e : E ≃ᵢ E') :
    G.IsStrictUnitDistRealizable E ↔ G.IsStrictUnitDistRealizable E' :=
  ⟨fun h ↦ h.of_isometry e.isometry, fun h ↦ h.of_isometry e.symm.isometry⟩

end IsometryEquiv

namespace SimpleGraph

/-! ### Prism translations in normed additive commutative groups -/

section NormedPrism

variable {V : Type*} {G : SimpleGraph V} {X : Type*} [NormedAddCommGroup X]

/-- Translating a unit-distance embedding `U : G.UnitDistEmbedding X` in a normed additive
commutative group along a unit vector `w` avoided by all pairwise vertex differences embeds the
prism `G □ ⊤` on `V × Fin 2` into `X`. -/
@[simps] def UnitDistEmbedding.prism (U : G.UnitDistEmbedding X) {w : X} (hw : ‖w‖ = 1)
    (hdiff : ∀ u₁ u₂ : V, U.p u₁ - U.p u₂ ≠ w) :
    (G □ (⊤ : SimpleGraph (Fin 2))).UnitDistEmbedding X where
  p := ⟨fun ub ↦ if ub.2 = 0 then U.p ub.1 else U.p ub.1 + w, by
    rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ heq
    by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0
    · simp only [hb₁, hb₂, ↓reduceIte] at heq
      exact Prod.ext (U.p.injective heq) (hb₁.trans hb₂.symm)
    · simp only [hb₁, hb₂, ↓reduceIte] at heq
      exact absurd (sub_eq_of_eq_add' heq) (hdiff u₁ u₂)
    · simp only [hb₁, hb₂, ↓reduceIte] at heq
      exact absurd (sub_eq_of_eq_add' heq.symm) (hdiff u₂ u₁)
    · simp only [hb₁, hb₂, ↓reduceIte, add_left_inj] at heq
      have hbfin : b₁ = b₂ := by omega
      exact Prod.ext (U.p.injective heq) hbfin⟩
  unit_dist {x y} hadj := by
    rcases x with ⟨u₁, b₁⟩
    rcases y with ⟨u₂, b₂⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rcases boxProd_adj.mp hadj with ⟨hG, hb⟩ | ⟨hK, hu⟩
    · dsimp only at hG hb
      subst hb
      by_cases hb₀ : b₁ = 0
      · simp only [hb₀, ↓reduceIte]
        exact U.unit_dist hG
      · simp only [hb₀, ↓reduceIte, dist_add_right]
        exact U.unit_dist hG
    · dsimp only at hK hu
      subst hu
      have hbne : b₁ ≠ b₂ := hK
      by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0
      · exact absurd (hb₁.trans hb₂.symm) hbne
      · simp only [hb₁, hb₂, ↓reduceIte, dist_eq_norm, sub_add_cancel_left, norm_neg, hw]
      · simp only [hb₁, hb₂, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, hw]
      · omega

/-- If `U : G.UnitDistEmbedding X` admits a unit vector `w` avoided by all pairwise differences of
embedded vertices, then the prism `G □ ⊤` on `V × Fin 2` is unit-distance realizable in `X`. -/
theorem IsUnitDistRealizable.prism (U : G.UnitDistEmbedding X) {w : X} (hw : ‖w‖ = 1)
    (hdiff : ∀ u₁ u₂ : V, U.p u₁ - U.p u₂ ≠ w) :
    (G □ (⊤ : SimpleGraph (Fin 2))).IsUnitDistRealizable X := ⟨U.prism hw hdiff⟩

end NormedPrism

/-! ### Finite point-set unit-distance counts and extremal unit-distance numbers -/

section ExtremalCounts

variable {V : Type*} {G : SimpleGraph V} {E E' : Type*} [MetricSpace E] [MetricSpace E']

/-- The number of unordered unit-distance pairs determined by a finite subset `S` of a metric space
`E`, defined as the edge count of the induced subgraph `(unitDistGraph E).induce S`. -/
noncomputable def unitDistCount (S : Finset E) : ℕ :=
  Nat.card ((unitDistGraph E).induce (S : Set E)).edgeSet

/-- Definitional expansion of `SimpleGraph.unitDistCount`. -/
theorem unitDistCount_def (S : Finset E) :
    unitDistCount S = Nat.card ((unitDistGraph E).induce (S : Set E)).edgeSet := rfl

/-- Express `unitDistCount S` as the cardinality of `edgeFinset` when adjacency on the induced
subgraph is decidable. -/
theorem unitDistCount_eq_card_edgeFinset (S : Finset E)
    [DecidableRel ((unitDistGraph E).induce (S : Set E)).Adj] :
    unitDistCount S = ((unitDistGraph E).induce (S : Set E)).edgeFinset.card := by
  rw [unitDistCount, Nat.card_eq_fintype_card, card_edgeSet]

/-- Double-counting formula for `2 * unitDistCount S` via ordered unit-distance pairs in `S ×ˢ S`
under decidable unit-distance relation. -/
theorem two_mul_unitDistCount_eq_card_filter (S : Finset E)
    [DecidablePred fun xy : E × E ↦ Dist.dist xy.1 xy.2 = 1] :
    2 * unitDistCount S =
      ((S ×ˢ S).filter fun xy ↦ Dist.dist xy.1 xy.2 = 1).card := by
  classical
  let H : SimpleGraph S := (unitDistGraph E).induce (S : Set E)
  have hcard : unitDistCount S = H.edgeFinset.card := unitDistCount_eq_card_edgeFinset S
  rw [hcard, H.two_mul_card_edgeFinset]
  refine Finset.card_bij (fun xy _ ↦ ((xy.1 : E), (xy.2 : E)))
    (fun xy hxy ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xy.1.property, xy.2.property⟩,
      (Finset.mem_filter.mp hxy).2⟩)
    (fun xy₁ xy₂ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun xy hxy ↦ ?_)
  rcases Finset.mem_filter.mp hxy with ⟨hprod, hd⟩
  rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
  exact ⟨(⟨xy.1, h1⟩, ⟨xy.2, h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

variable (E) in
/-- The extremal unit-distance number `u_E(n)` of a metric space `E` on `n` vertices: the supremum
of `|E(G)|` over all simple graphs `G` on `Fin n` that are unit-distance realizable in `E`
(defaulting to `0` when `E` has fewer than `n` points). -/
noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E ∧ Nat.card G.edgeSet = m}

variable (E) in
/-- Definitional expansion of `SimpleGraph.maxUnitDistances`. -/
theorem maxUnitDistances_def (n : ℕ) : maxUnitDistances E n =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E ∧ Nat.card G.edgeSet = m} :=
  rfl

/-- The extremal unit-distance number `u_m(n)` of `m`-dimensional Euclidean space
`EuclideanSpace ℝ (Fin m)` on `n` points. -/
noncomputable def euclideanMaxUnitDistances (m n : ℕ) : ℕ :=
  maxUnitDistances (EuclideanSpace ℝ (Fin m)) n

/-- Definitional expansion of `SimpleGraph.euclideanMaxUnitDistances`. -/
theorem euclideanMaxUnitDistances_def (m n : ℕ) :
    euclideanMaxUnitDistances m n = maxUnitDistances (EuclideanSpace ℝ (Fin m)) n := rfl

/-- Erdős's planar extremal unit-distance function `u_2(n)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarMaxUnitDistances (n : ℕ) : ℕ :=
  maxUnitDistances (EuclideanSpace ℝ (Fin 2)) n

/-- Definitional expansion of `SimpleGraph.planarMaxUnitDistances`. -/
theorem planarMaxUnitDistances_def (n : ℕ) :
    planarMaxUnitDistances n = maxUnitDistances (EuclideanSpace ℝ (Fin 2)) n := rfl

/-- `planarMaxUnitDistances` coincides with `euclideanMaxUnitDistances 2`. -/
theorem planarMaxUnitDistances_eq_euclideanMaxUnitDistances (n : ℕ) :
    planarMaxUnitDistances n = euclideanMaxUnitDistances 2 n := rfl

/-! ### Double counting, subgraph/point-set equivalence, and monotonicity -/

/-- Handshaking double-counting identity for `unitDistCount S`: twice the number of unit-distance
edges in `S` equals the sum over `x ∈ S` of the number of unit neighbors of `x` in `S`. -/
theorem two_mul_unitDistCount_eq_sum (S : Finset E) :
    2 * unitDistCount S = ∑ x ∈ S, Set.ncard {y ∈ (S : Set E) | Dist.dist x y = 1} := by
  classical
  let H : SimpleGraph S := (unitDistGraph E).induce (S : Set E)
  rw [unitDistCount_eq_card_edgeFinset S, ← H.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← H.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  exact Set.ncard_congr (fun y _ ↦ (y : E)) (fun y hy ↦ ⟨y.property, hy⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩)

/-- Every finite point set `S ⊆ E` determines at most `(|S|).choose 2` unit distances. -/
theorem unitDistCount_le_choose_two (S : Finset E) : unitDistCount S ≤ S.card.choose 2 := by
  classical
  rw [unitDistCount_eq_card_edgeFinset S]
  simpa [Fintype.card_coe] using
    ((unitDistGraph E).induce (S : Set E)).card_edgeFinset_le_card_choose_two

/-- The empty point set determines `0` unit-distance pairs. -/
@[simp, grind =] theorem unitDistCount_empty : unitDistCount (∅ : Finset E) = 0 :=
  Nat.eq_zero_of_le_zero (unitDistCount_le_choose_two (∅ : Finset E))

/-- A singleton point set determines `0` unit-distance pairs. -/
@[simp, grind =] theorem unitDistCount_singleton (x : E) : unitDistCount ({x} : Finset E) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using unitDistCount_le_choose_two ({x} : Finset E))

variable (E) in
private theorem bddAbove_realizableEdgeCounts (n : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsUnitDistRealizable E ∧ Nat.card G.edgeSet = m} := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨G, _, rfl⟩
  classical
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  simpa using G.card_edgeFinset_le_card_choose_two

/-- Any unit-distance realizable simple graph `G` on `Fin n` has at most `maxUnitDistances E n`
edges. -/
theorem natCard_edgeSet_le_maxUnitDistances {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsUnitDistRealizable E) :
    Nat.card G.edgeSet ≤ maxUnitDistances E n :=
  le_csSup (bddAbove_realizableEdgeCounts E n) ⟨G, hG, rfl⟩

/-- Any unit-distance realizable finite simple graph `G` on a `Fintype` vertex set of cardinality
`n` has `#G.edgeFinset ≤ maxUnitDistances E n`. -/
theorem card_edgeFinset_le_maxUnitDistances [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hn : Fintype.card V = n) (hG : G.IsUnitDistRealizable E) :
    G.edgeFinset.card ≤ maxUnitDistances E n := by
  let σ : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let G' : SimpleGraph (Fin n) := G.comap σ
  let e : G' ≃g G := ⟨σ, Iff.rfl⟩
  have hG' : G'.IsUnitDistRealizable E := (e.isUnitDistRealizable_iff).mpr hG
  have hcard : G.edgeFinset.card = Nat.card G'.edgeSet := by
    rw [← G.card_edgeSet, ← Fintype.card_congr e.mapEdgeSet, ← Nat.card_eq_fintype_card]
  rw [hcard]
  exact natCard_edgeSet_le_maxUnitDistances hG'

/-- Unconditional upper-bound principle for `maxUnitDistances E n` (valid even when `E` has fewer
than `n` points, since `sSup ∅ = 0 ≤ k` in `ℕ`). -/
theorem maxUnitDistances_le_of_forall {n k : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E → Nat.card G.edgeSet ≤ k) :
    maxUnitDistances E n ≤ k := by
  let A : Set ℕ :=
    {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E ∧ Nat.card G.edgeSet = m}
  change sSup A ≤ k
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA, sSup_empty]
    exact Nat.zero_le k
  · exact csSup_le hA fun m ⟨G, hG, hm⟩ ↦ hm ▸ h G hG

/-- Characterization of `maxUnitDistances E n ≤ k`: it holds iff every unit-distance realizable
simple graph on `Fin n` has at most `k` edges. -/
theorem maxUnitDistances_le_iff {n k : ℕ} : maxUnitDistances E n ≤ k ↔
      ∀ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E → Nat.card G.edgeSet ≤ k :=
  ⟨fun hle _ hG ↦ (natCard_edgeSet_le_maxUnitDistances hG).trans hle,
    maxUnitDistances_le_of_forall⟩

/-- The unit-distance count of any finite subset `S ⊆ E` is bounded above by
`maxUnitDistances E S.card`. -/
theorem unitDistCount_le_maxUnitDistances (S : Finset E) :
    unitDistCount S ≤ maxUnitDistances E S.card := by
  let σ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let H : SimpleGraph S := (unitDistGraph E).induce (S : Set E)
  let G : SimpleGraph (Fin S.card) := H.comap σ
  let e : G ≃g H := ⟨σ, Iff.rfl⟩
  have hH : H.StrictUnitDistEmbedding E :=
    { p := Function.Embedding.subtype _
      adj_iff := Iff.rfl }
  have hG : G.IsStrictUnitDistRealizable E := ⟨hH.iso e.symm⟩
  have hcard : unitDistCount S = Nat.card G.edgeSet :=
    Nat.card_congr e.symm.mapEdgeSet
  rw [hcard]
  exact natCard_edgeSet_le_maxUnitDistances hG.isUnitDistRealizable

/-- Variant of `unitDistCount_le_maxUnitDistances` when `S.card = n` is given as an equality. -/
theorem unitDistCount_le_maxUnitDistances_of_card_eq {S : Finset E} {n : ℕ} (hS : S.card = n) :
    unitDistCount S ≤ maxUnitDistances E n := hS ▸ unitDistCount_le_maxUnitDistances S

/-- Whenever `E` contains an `n`-element subset, `maxUnitDistances E n` is attained as
`unitDistCount S` for some `n`-element subset `S ⊆ E`. -/
theorem exists_finset_card_eq_unitDistCount_eq {n : ℕ} (hE : ∃ S₀ : Finset E, S₀.card = n) :
    ∃ S : Finset E, S.card = n ∧ unitDistCount S = maxUnitDistances E n := by
  classical
  obtain ⟨S₀, hS₀⟩ := hE
  let A : Set ℕ :=
    {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E ∧ Nat.card G.edgeSet = m}
  have hbot : (⊥ : SimpleGraph (Fin n)).IsUnitDistRealizable E := by
    let σ₀ : Fin n ≃ S₀ := (Fintype.equivFinOfCardEq ((Fintype.card_coe S₀).trans hS₀)).symm
    exact ⟨UnitDistEmbedding.bot (σ₀.toEmbedding.trans (Function.Embedding.subtype _))⟩
  have hne : A.Nonempty := ⟨Nat.card (⊥ : SimpleGraph (Fin n)).edgeSet, ⊥, hbot, rfl⟩
  have hmem : sSup A ∈ A := Nat.sSup_mem hne (bddAbove_realizableEdgeCounts E n)
  obtain ⟨G, ⟨U⟩, hGcard⟩ := hmem
  let S : Finset E := Finset.univ.map U.p
  have hScard : S.card = n := by simp [S]
  refine ⟨S, hScard, le_antisymm (unitDistCount_le_maxUnitDistances_of_card_eq hScard) ?_⟩
  change sSup A ≤ unitDistCount S
  rw [← hGcard]
  let H : SimpleGraph S := (unitDistGraph E).induce (S : Set E)
  let f : G.Copy H :=
    { toHom :=
        { toFun := fun i ↦ ⟨U.p i, Finset.mem_map_of_mem U.p (Finset.mem_univ i)⟩
          map_rel' := fun ha ↦ U.unit_dist ha }
      injective' := fun i j hij ↦ U.p.injective (congrArg Subtype.val hij) }
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

/-- Whenever `E` contains an `n`-element subset, `maxUnitDistances E n` is attained by a *strictly*
unit-distance realizable simple graph on `Fin n`. -/
theorem exists_strictUnitDistRealizable_natCard_edgeSet_eq {n : ℕ}
    (hE : ∃ S₀ : Finset E, S₀.card = n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsStrictUnitDistRealizable E ∧ Nat.card G.edgeSet = maxUnitDistances E n := by
  obtain ⟨S, hScard, hScount⟩ := exists_finset_card_eq_unitDistCount_eq hE
  let σ : Fin n ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hScard)).symm
  let H : SimpleGraph S := (unitDistGraph E).induce (S : Set E)
  let G : SimpleGraph (Fin n) := H.comap σ
  let e : G ≃g H := ⟨σ, Iff.rfl⟩
  have hH : H.StrictUnitDistEmbedding E :=
    { p := Function.Embedding.subtype _
      adj_iff := Iff.rfl }
  refine ⟨G, ⟨hH.iso e.symm⟩, ?_⟩
  rw [← hScount]
  exact Nat.card_congr e.mapEdgeSet

variable (E) in
/-- Universal binomial upper bound `u_E(n) ≤ n.choose 2`. -/
theorem maxUnitDistances_le_choose_two (n : ℕ) : maxUnitDistances E n ≤ n.choose 2 :=
  maxUnitDistances_le_of_forall fun G _ ↦ by
    classical
    rw [Nat.card_eq_fintype_card, G.card_edgeSet]
    simpa using G.card_edgeFinset_le_card_choose_two

variable (E) in
/-- The extremal unit-distance number on `0` points is `0`. -/
@[simp, grind =] theorem maxUnitDistances_zero : maxUnitDistances E 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxUnitDistances_le_choose_two E 0)

variable (E) in
/-- The extremal unit-distance number on `1` point is `0`. -/
@[simp, grind =] theorem maxUnitDistances_one : maxUnitDistances E 1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using maxUnitDistances_le_choose_two E 1)

/-- Pushforward monotonicity of `maxUnitDistances` along a metric isometry `f : E → E'`. -/
theorem maxUnitDistances_le_of_isometry {f : E → E'} (hf : Isometry f) (n : ℕ) :
    maxUnitDistances E n ≤ maxUnitDistances E' n :=
  maxUnitDistances_le_of_forall fun _ hG ↦
    natCard_edgeSet_le_maxUnitDistances (hG.of_isometry hf)

end ExtremalCounts

end SimpleGraph

/-- Isometric metric spaces have identical extremal unit-distance functions. -/
theorem IsometryEquiv.maxUnitDistances_eq {E E' : Type*} [MetricSpace E] [MetricSpace E']
    (e : E ≃ᵢ E') (n : ℕ) :
    SimpleGraph.maxUnitDistances E n = SimpleGraph.maxUnitDistances E' n :=
  le_antisymm (SimpleGraph.maxUnitDistances_le_of_isometry e.isometry n)
    (SimpleGraph.maxUnitDistances_le_of_isometry e.symm.isometry n)

namespace SimpleGraph

/-! ### Dimensional and vertex-count monotonicity -/

section Monotonicity

/-- Canonical coordinate-zero-padding linear isometry from `ℝ^m` into `ℝ^{m'}` for `m ≤ m'`. -/
noncomputable def euclideanZeroPad {m m' : ℕ} (h : m ≤ m') :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m') :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h)

/-- Definitional expansion of `SimpleGraph.euclideanZeroPad`. -/
theorem euclideanZeroPad_def {m m' : ℕ} (h : m ≤ m') :
    euclideanZeroPad h = LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) := rfl

/-- On the first `m` coordinates, `SimpleGraph.euclideanZeroPad` agrees with the input vector. -/
@[simp, grind =]
theorem euclideanZeroPad_apply_castLE {m m' : ℕ} (h : m ≤ m') (x : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    euclideanZeroPad h x (Fin.castLE h i) = x i := by
  change Function.extend (Fin.castLEEmb h) x.ofLp 0 (Fin.castLEEmb h i) = x i
  exact (Fin.castLEEmb h).injective.extend_apply x.ofLp 0 i

/-- On coordinates with index `j ≥ m`, `SimpleGraph.euclideanZeroPad` evaluates to `0`. -/
theorem euclideanZeroPad_apply_of_le {m m' : ℕ} (h : m ≤ m') (x : EuclideanSpace ℝ (Fin m))
    {j : Fin m'} (hj : m ≤ j) :
    euclideanZeroPad h x j = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨i, hi⟩ ↦ ?_) x
  have hval : (i : ℕ) = j := congrArg Fin.val hi
  omega

/-- Dimensional monotonicity of Euclidean extremal unit-distance counts: `u_m(n) ≤ u_{m'}(n)`
whenever `m ≤ m'`. -/
theorem euclideanMaxUnitDistances_mono_dim {m m' : ℕ} (h : m ≤ m') (n : ℕ) :
    euclideanMaxUnitDistances m n ≤ euclideanMaxUnitDistances m' n :=
  maxUnitDistances_le_of_isometry (euclideanZeroPad h).isometry n

/-- Vertex-count step monotonicity: if `E` contains at least `n + 1` points, then
`maxUnitDistances E n ≤ maxUnitDistances E (n + 1)`. -/
theorem maxUnitDistances_le_succ_of_exists_finset {E : Type*} [MetricSpace E] {n : ℕ}
    (hE : ∃ T : Finset E, T.card = n + 1) :
    maxUnitDistances E n ≤ maxUnitDistances E (n + 1) := by
  classical
  obtain ⟨T, hT⟩ := hE
  refine maxUnitDistances_le_of_forall fun G ⟨U⟩ ↦ ?_
  let img : Finset E := Finset.univ.map U.p
  have himg : img.card < T.card := by simp [img, hT]
  obtain ⟨z, _, hz_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  have hz_ne : ∀ i : Fin n, U.p i ≠ z := fun i hi ↦
    hz_not_mem (hi ▸ Finset.mem_map_of_mem U.p (Finset.mem_univ i))
  let G' : SimpleGraph (Fin (n + 1)) :=
    { Adj := fun a b ↦
        ∃ (ha : (a : ℕ) < n) (hb : (b : ℕ) < n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
      symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  let p' : Fin (n + 1) ↪ E :=
    ⟨fun a ↦ if ha : (a : ℕ) < n then U.p ⟨a, ha⟩ else z, by
      intro a b hab
      dsimp only at hab
      by_cases ha : (a : ℕ) < n <;> by_cases hb : (b : ℕ) < n
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hfin : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := U.p.injective hab
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hfin)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab (hz_ne ⟨a, ha⟩)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (hz_ne ⟨b, hb⟩)
      · omega⟩
  have hG' : G'.IsUnitDistRealizable E :=
    ⟨{ p := p'
       unit_dist := fun {a b} ⟨ha, hb, hadj⟩ ↦ by
         have hpa : p' a = U.p ⟨a, ha⟩ := dite_eq_left ha
         have hpb : p' b = U.p ⟨b, hb⟩ := dite_eq_left hb
         rw [hpa, hpb]
         exact U.unit_dist hadj }⟩
  let ι : G →g G' :=
    { toFun := Fin.castSucc
      map_rel' := fun {i j} hadj ↦ ⟨i.isLt, j.isLt, hadj⟩ }
  let c : G.Copy G' := ⟨ι, Fin.castSucc_injective n⟩
  exact (Nat.card_le_card_of_injective c.mapEdgeSet c.mapEdgeSet.injective).trans
    (natCard_edgeSet_le_maxUnitDistances hG')

/-- On any infinite metric space `E`, `n ↦ maxUnitDistances E n` is monotone on all of `ℕ`. -/
theorem maxUnitDistances_mono {E : Type*} [MetricSpace E] [Infinite E] :
    Monotone (maxUnitDistances E) :=
  monotone_nat_of_le_succ fun n ↦
    maxUnitDistances_le_succ_of_exists_finset (Infinite.exists_subset_card_eq E (n + 1))

end Monotonicity

/-! ### Exact one-dimensional formulas, `χ(unitDistGraph ℝ) = 2`, and separation witnesses -/

section OneDimensional

/-- Every nonempty finite subset `S ⊆ ℝ` determines at most `|S| - 1` unit distances. -/
theorem unitDistCount_real_le {S : Finset ℝ} (hS : S.Nonempty) : unitDistCount S ≤ S.card - 1 := by
  classical
  let H : SimpleGraph S := (unitDistGraph ℝ).induce (S : Set ℝ)
  rw [unitDistCount_eq_card_edgeFinset S]
  let xmax : ℝ := S.max' hS
  have hxmax : xmax ∈ S := Finset.max'_mem S hS
  rw [← Finset.card_erase_of_mem hxmax, ← H.card_edgeSet, ← Fintype.card_coe]
  let φ : H.edgeSet → ℝ :=
    Sym2.lift ⟨fun a b : S ↦ min (a : ℝ) (b : ℝ), fun a b ↦ min_comm _ _⟩ ∘ Subtype.val
  have hpair : ∀ {x y : S}, H.Adj x y →
      min (x : ℝ) (y : ℝ) < xmax ∧
        (s(x, y) : Sym2 S).map Subtype.val =
          s(min (x : ℝ) (y : ℝ), min (x : ℝ) (y : ℝ) + 1) := by
    intro x y hxy
    have hd : |(x : ℝ) - (y : ℝ)| = 1 := by
      change Dist.dist (x : ℝ) (y : ℝ) = 1 at hxy
      rwa [Real.dist_eq] at hxy
    rcases le_total (x : ℝ) (y : ℝ) with hle | hge
    · have hy : (y : ℝ) = (x : ℝ) + 1 := by rw [abs_of_nonpos (by linarith)] at hd; linarith
      have hxb : (y : ℝ) ≤ xmax := Finset.le_max' S y y.property
      rw [min_eq_left hle]; exact ⟨by linarith, by simp [hy]⟩
    · have hx : (x : ℝ) = (y : ℝ) + 1 := by rw [abs_of_nonneg (by linarith)] at hd; linarith
      have hxa : (x : ℝ) ≤ xmax := Finset.le_max' S x x.property
      rw [min_eq_right hge]; refine ⟨by linarith, ?_⟩
      rw [Sym2.eq_swap]; simp [hx]
  have hmem : ∀ e : H.edgeSet, φ e ∈ S.erase xmax := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    have hlt := (hpair he).1
    change min (a : ℝ) (b : ℝ) ∈ S.erase xmax
    rcases le_total (a : ℝ) (b : ℝ) with hle | hge
    · rw [min_eq_left hle] at hlt ⊢; exact Finset.mem_erase.mpr ⟨hlt.ne, a.property⟩
    · rw [min_eq_right hge] at hlt ⊢; exact Finset.mem_erase.mpr ⟨hlt.ne, b.property⟩
  refine Fintype.card_le_of_injective (fun e ↦ ⟨φ e, hmem e⟩) fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ ?_
  apply Subtype.ext; have hφ : φ ⟨e₁, he₁⟩ = φ ⟨e₂, he₂⟩ := congrArg Subtype.val h
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  change min (a₁ : ℝ) (b₁ : ℝ) = min (a₂ : ℝ) (b₂ : ℝ) at hφ
  exact Sym2.map.injective Subtype.val_injective
    (by rw [(hpair he₁).2, (hpair he₂).2, hφ])

/-- Explicit strict unit-distance embedding `i ↦ (i : ℝ)` of `pathGraph n` into `ℝ`. -/
@[simps] def pathGraphStrictUnitDistEmbeddingReal (n : ℕ) :
    (pathGraph n).StrictUnitDistEmbedding ℝ where
  p := ⟨fun i : Fin n ↦ ((i : ℕ) : ℝ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩
  adj_iff {u v} := by
    change (pathGraph n).Adj u v ↔ Dist.dist ((u : ℕ) : ℝ) ((v : ℕ) : ℝ) = 1
    rw [pathGraph_adj, Real.dist_eq]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro (huv | hvu)
      · have hv : ((v : ℕ) : ℝ) = (u : ℕ) + 1 := by exact_mod_cast huv.symm
        rw [hv, show ((u : ℕ) : ℝ) - ((u : ℕ) + 1) = -1 by ring]; norm_num
      · have hu : ((u : ℕ) : ℝ) = (v : ℕ) + 1 := by exact_mod_cast hvu.symm
        rw [hu, show ((v : ℕ) : ℝ) + 1 - (v : ℕ) = 1 by ring]; norm_num
    · rw [abs_eq (by positivity)] at hd
      rcases hd with hpos | hneg
      · exact Or.inr (by exact_mod_cast (by linarith : ((v : ℕ) : ℝ) + 1 = (u : ℕ)))
      · exact Or.inl (by exact_mod_cast (by linarith : ((u : ℕ) : ℝ) + 1 = (v : ℕ)))

/-- Every path graph `pathGraph n` is strictly unit-distance realizable in `ℝ`. -/
theorem isStrictUnitDistRealizable_pathGraph_real (n : ℕ) :
    (pathGraph n).IsStrictUnitDistRealizable ℝ := ⟨pathGraphStrictUnitDistEmbeddingReal n⟩

private theorem card_edgeFinset_pathGraph (n : ℕ) : (pathGraph n).edgeFinset.card = n - 1 := by
  rcases n with _ | _ | m
  · simp [Subsingleton.elim (pathGraph 0) ⊥]
  · simp [Subsingleton.elim (pathGraph 1) ⊥]
  · simp only [Nat.add_sub_cancel]
    have hbij : (pathGraph (m + 2)).edgeFinset =
        Finset.univ.image (fun i : Fin (m + 1) ↦ s(i.castSucc, i.succ)) := by
      ext e; simp only [mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, pathGraph_adj]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · rintro (huv | hvu)
        · exact ⟨⟨u.val, by omega⟩, by rw [show (⟨u.val, _⟩ : Fin (m + 1)).castSucc = u from
            Fin.ext rfl, show (⟨u.val, _⟩ : Fin (m + 1)).succ = v from Fin.ext huv]⟩
        · exact ⟨⟨v.val, by omega⟩, by rw [show (⟨v.val, _⟩ : Fin (m + 1)).castSucc = v from
            Fin.ext rfl, show (⟨v.val, _⟩ : Fin (m + 1)).succ = u from Fin.ext hvu, Sym2.eq_swap]⟩
      · rcases Sym2.eq_iff.mp hi.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> rfl
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ h1
      · have v1 : i.val = j.val + 1 := congrArg Fin.val h1
        have v2 : i.val + 1 = j.val := congrArg Fin.val h2; omega

/-- At `n = 0`, the extremal unit-distance number on `ℝ` is `0`. -/
theorem maxUnitDistances_real_zero : maxUnitDistances ℝ 0 = 0 := maxUnitDistances_zero ℝ

/-- Exact one-dimensional extremal unit-distance formula on `ℝ`: `u_ℝ(n) = n - 1` for every
`n ≥ 1`. -/
theorem maxUnitDistances_real_of_pos {n : ℕ} (hn : 1 ≤ n) : maxUnitDistances ℝ n = n - 1 := by
  apply le_antisymm
  · obtain ⟨S, hScard, hScount⟩ :=
      exists_finset_card_eq_unitDistCount_eq (E := ℝ) (Infinite.exists_subset_card_eq ℝ n)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hScount, ← hScard]
    exact unitDistCount_real_le hSne
  · have hreal : (pathGraph n).IsUnitDistRealizable ℝ :=
      (isStrictUnitDistRealizable_pathGraph_real n).isUnitDistRealizable
    have hle := card_edgeFinset_le_maxUnitDistances (Fintype.card_fin n) hreal
    rwa [card_edgeFinset_pathGraph] at hle

private noncomputable def euclideanOneIsometric : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    simp only [edist_dist, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- At `n = 0`, `euclideanMaxUnitDistances 1 0 = 0`. -/
@[simp, grind =] theorem euclideanMaxUnitDistances_one_zero : euclideanMaxUnitDistances 1 0 = 0 :=
  maxUnitDistances_zero _

/-- Exact one-dimensional Euclidean extremal unit-distance formula: `u_1(n) = n - 1` for every
`n ≥ 1`. -/
theorem euclideanMaxUnitDistances_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    euclideanMaxUnitDistances 1 n = n - 1 := by
  rw [euclideanMaxUnitDistances, euclideanOneIsometric.maxUnitDistances_eq,
    maxUnitDistances_real_of_pos hn]

/-- The ambient unit-distance graph of `ℝ` is `2`-colorable via `x ↦ ⌊x⌋ mod 2`. -/
theorem colorable_two_unitDistGraph_real : (unitDistGraph ℝ).Colorable 2 := by
  refine ⟨Coloring.mk (fun x : ℝ ↦ ⟨(⌊x⌋ % 2).toNat, by omega⟩) ?_⟩
  intro x y hxy heq
  have hval : (⌊x⌋ % 2).toNat = (⌊y⌋ % 2).toNat := congrArg Fin.val heq
  have hmod : ⌊x⌋ % 2 = ⌊y⌋ % 2 := by
    have hx : 0 ≤ ⌊x⌋ % 2 := Int.emod_nonneg _ (by norm_num)
    have hy : 0 ≤ ⌊y⌋ % 2 := Int.emod_nonneg _ (by norm_num)
    omega
  change Dist.dist x y = 1 at hxy
  rw [Real.dist_eq, abs_eq (by positivity)] at hxy
  rcases hxy with hsub | hsub
  · rw [show y = x - 1 by linarith, Int.floor_sub_one] at hmod; omega
  · rw [show y = x + 1 by linarith, Int.floor_add_one] at hmod; omega

/-- The ambient unit-distance graph of `ℝ` is not `1`-colorable since `0` and `1` lie at unit
distance. -/
theorem not_colorable_one_unitDistGraph_real : ¬ (unitDistGraph ℝ).Colorable 1 := by
  rw [colorable_one_iff]; intro hbot
  have hadj : (unitDistGraph ℝ).Adj 0 1 := by simp [unitDistGraph_adj, Real.dist_eq]
  rw [hbot] at hadj; exact hadj

/-- Exact chromatic number of the one-dimensional ambient unit-distance graph:
`χ(unitDistGraph ℝ) = 2`. -/
theorem chromaticNumber_unitDistGraph_real : (unitDistGraph ℝ).chromaticNumber = 2 := by
  have heq : ((2 : ℕ∞) : ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [heq, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_two_unitDistGraph_real, not_colorable_one_unitDistGraph_real⟩

/-- The triangle `K_3 = (⊤ : SimpleGraph (Fin 3))` is not unit-distance realizable in `ℝ`. -/
theorem not_isUnitDistRealizable_top_fin_three_real :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsUnitDistRealizable ℝ := by
  intro hreal; have hchi := hreal.chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin, chromaticNumber_unitDistGraph_real] at hchi
  norm_cast at hchi

/-- Non-vacuity and separation witness on `Fin 3` in `ℝ`: `pathGraph 3` is strictly unit-distance
realizable in `ℝ`, whereas the complete graph `⊤` on `Fin 3` is not even weakly unit-distance
realizable in `ℝ`. -/
theorem exists_isStrictUnitDistRealizable_and_not_isUnitDistRealizable_real :
    (∃ G : SimpleGraph (Fin 3), G.IsStrictUnitDistRealizable ℝ) ∧
      (∃ H : SimpleGraph (Fin 3), ¬ H.IsUnitDistRealizable ℝ) :=
  ⟨⟨pathGraph 3, isStrictUnitDistRealizable_pathGraph_real 3⟩,
    ⟨⊤, not_isUnitDistRealizable_top_fin_three_real⟩⟩

end OneDimensional

end SimpleGraph
