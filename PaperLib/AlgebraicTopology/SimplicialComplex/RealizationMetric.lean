module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite

/-!
# Piecewise-$\ell^1$ Path Metric on Simplicial Complex Geometric Realizations

This module equips the geometric realization `K.Realization` of an abstract simplicial complex `K`
with the canonical piecewise-$\ell^1$ path metric (`AbstractSimplicialComplex.SimplicialMetric K`),
defined as the infimum of chain lengths whose individual steps lie in a common simplex
$\sigma \in K$ and have half-$\ell^1$ length $\frac{1}{2} \sum_{v} |x_v - y_v|$.

## Main declarations

- `AbstractSimplicialComplex.SimplicialMetric`,
  `AbstractSimplicialComplex.SimplicialMetric.toRealizationEquiv`,
  `AbstractSimplicialComplex.SimplicialMetric.vertex`:
  type wrapper on `K.Realization` avoiding topology typeclass diamonds with the weak topology.
- `AbstractSimplicialComplex.l1HalfDist`, `AbstractSimplicialComplex.SameSimplex`,
  `AbstractSimplicialComplex.SimplexChain`, `AbstractSimplicialComplex.realDist`:
  piecewise-$\ell^1$ simplex step length, simplicial chains, and path-infimum distance.
- `AbstractSimplicialComplex.metricSpaceSimplicialMetric`,
  `AbstractSimplicialComplex.instMetricSpaceSimplicialMetric`,
  `AbstractSimplicialComplex.dist_vertex`, `AbstractSimplicialComplex.abs_sub_le_dist`:
  `MetricSpace` structure whenever `K.oneSkeleton.Connected`, exact vertex isometry onto
  `K.oneSkeleton.dist`, and coordinatewise $1$-Lipschitz non-degeneracy.
- `AbstractSimplicialComplex.toWithGraphDist`,
  `AbstractSimplicialComplex.isQuasiIsometry_toWithGraphDist`,
  `AbstractSimplicialComplex.isQuasiIsometry_withGraphDist_to_simplicialMetric`,
  `AbstractSimplicialComplex.isQuasiIsometric_simplicialMetric_withGraphDist`,
  `AbstractSimplicialComplex.instIsRoughlyGeodesicSimplicialMetric`,
  `AbstractSimplicialComplex.instIsGromovHyperbolicSimplicialMetric`:
  $(1, 2)$-quasi-isometry with `K.oneSkeleton.WithGraphDist`, $4$-rough geodesicity, and
  Gromov hyperbolicity transfer.
- `AbstractSimplicialComplex.simplicialMetricHomeomorph`,
  `AbstractSimplicialComplex.properSpace_simplicialMetric_of_finite_vertex_stars`,
  `AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite`:
  coincidence with the weak topology and properness when vertex stars or `1`-skeleton degrees are
  finite.
- `AbstractSimplicialComplex.simplicialMetricMap`,
  `AbstractSimplicialComplex.isQuasiIsometry_simplicialMetricMap_skeleton_le`,
  `AbstractSimplicialComplex.simplicialActionIso`,
  `AbstractSimplicialComplex.exists_dist_simplicialActionIso_le_of_finite_quotient`:
  $1$-Lipschitz subcomplex inclusions, skeleton quasi-isometries, isometric group actions, and
  cocompactness from finite vertex-orbit or simplicial quotients.
- Concrete `[Nontrivial]` witnesses on `⊤ : AbstractSimplicialComplex (Fin 2)` and the infinite
  integer line complex.
-/

@[expose] public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped NNReal

namespace AbstractSimplicialComplex

/-! ### 1. Carrier Type `SimplicialMetric` -/

section Carrier

variable {V : Type*}

/-- Type copy of `K.Realization` carrying the piecewise-$\ell^1$ simplicial path metric
`realDist K`. Using a thin wrapper avoids typeclass diamonds with the weak topology on
`K.Realization`. -/
@[ext]
structure SimplicialMetric (K : AbstractSimplicialComplex V) where
  /-- Wraps a point of `K.Realization` in `K.SimplicialMetric`. -/
  ofRealization ::
  /-- Extracts the underlying point in `K.Realization`. -/
  toRealization : K.Realization

variable (K : AbstractSimplicialComplex V)

@[simp]
theorem SimplicialMetric.toRealization_ofRealization (x : K.Realization) :
    (SimplicialMetric.ofRealization x).toRealization = x := rfl

@[simp]
theorem SimplicialMetric.ofRealization_toRealization (x : K.SimplicialMetric) :
    SimplicialMetric.ofRealization x.toRealization = x := rfl

/-- `SimplicialMetric.ofRealization` is injective. -/
theorem SimplicialMetric.ofRealization_injective :
    Function.Injective (SimplicialMetric.ofRealization (K := K)) :=
  fun _ _ h ↦ congrArg SimplicialMetric.toRealization h

/-- `SimplicialMetric.toRealization` is injective. -/
theorem SimplicialMetric.toRealization_injective :
    Function.Injective (SimplicialMetric.toRealization (K := K)) :=
  fun _ _ h ↦ SimplicialMetric.ext h

/-- Canonical bijection between `K.SimplicialMetric` and `K.Realization`. -/
def SimplicialMetric.toRealizationEquiv : K.SimplicialMetric ≃ K.Realization where
  toFun := SimplicialMetric.toRealization
  invFun := SimplicialMetric.ofRealization
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem SimplicialMetric.toRealizationEquiv_apply (x : K.SimplicialMetric) :
    SimplicialMetric.toRealizationEquiv K x = x.toRealization := rfl

@[simp]
theorem SimplicialMetric.toRealizationEquiv_symm_apply (x : K.Realization) :
    (SimplicialMetric.toRealizationEquiv K).symm x = SimplicialMetric.ofRealization x := rfl

/-- The vertex of `K.SimplicialMetric` corresponding to `v : V`. -/
noncomputable def SimplicialMetric.vertex (v : V) : K.SimplicialMetric :=
  SimplicialMetric.ofRealization (K.vertex v)

@[simp]
theorem SimplicialMetric.toRealization_vertex (v : V) :
    (SimplicialMetric.vertex K v).toRealization = K.vertex v := rfl

/-- Distinct vertices map to distinct points in `K.SimplicialMetric`. -/
theorem SimplicialMetric.vertex_injective : Function.Injective (SimplicialMetric.vertex K) :=
  fun _ _ h ↦ AbstractSimplicialComplex.vertex_injective K
    (congrArg SimplicialMetric.toRealization h)

noncomputable instance instInhabitedSimplicialMetric [Inhabited V] : Inhabited K.SimplicialMetric :=
  ⟨SimplicialMetric.vertex K default⟩

instance instNonemptySimplicialMetric [Nonempty V] : Nonempty K.SimplicialMetric :=
  ⟨SimplicialMetric.vertex K (Classical.arbitrary V)⟩

instance instNontrivialSimplicialMetric [Nontrivial V] : Nontrivial K.SimplicialMetric := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  exact ⟨SimplicialMetric.vertex K u, SimplicialMetric.vertex K v,
    fun h ↦ hne (SimplicialMetric.vertex_injective K h)⟩

end Carrier

/-! ### 2. Simplex Steps, Chains, and Piecewise-$\ell^1$ Distance -/

section L1AndChains

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- Half-$\ell^1$ coordinate distance $\frac{1}{2} \sum_{v} |x_v - y_v|$ between two points
of `K.Realization`. -/
noncomputable def l1HalfDist (x y : K.Realization) : ℝ :=
  (1 / 2 : ℝ) * (x.val - y.val).sum (fun _ r ↦ |r|)

/-- Definitional unfolding of `AbstractSimplicialComplex.l1HalfDist`. -/
lemma l1HalfDist_def (x y : K.Realization) :
    l1HalfDist K x y = (1 / 2 : ℝ) * (x.val - y.val).sum (fun _ r ↦ |r|) := rfl

/-- Over any `Finset V` containing the supports of `x` and `y`, `l1HalfDist K x y` equals
$\frac{1}{2} \sum_{v \in s} |x_v - y_v|$. -/
theorem l1HalfDist_eq_sum {x y : K.Realization} {s : Finset V}
    (hx : x.val.support ⊆ s) (hy : y.val.support ⊆ s) :
    l1HalfDist K x y = (1 / 2 : ℝ) * ∑ v ∈ s, |x.val v - y.val v| := by
  classical
  rw [l1HalfDist_def, Finsupp.sum]
  congr 1
  refine Finset.sum_subset (Finsupp.support_sub.trans (Finset.union_subset hx hy))
    fun v _ hv ↦ ?_
  have h0 : x.val v - y.val v = 0 := by simpa using Finsupp.notMem_support_iff.mp hv
  simp [h0]

/-- `l1HalfDist` is nonnegative. -/
theorem l1HalfDist_nonneg (x y : K.Realization) : 0 ≤ l1HalfDist K x y :=
  mul_nonneg (by positivity) (Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `l1HalfDist` from a point to itself is zero. -/
@[simp]
theorem l1HalfDist_self (x : K.Realization) : l1HalfDist K x x = 0 := by simp [l1HalfDist_def]

/-- `l1HalfDist` is symmetric. -/
theorem l1HalfDist_comm (x y : K.Realization) : l1HalfDist K x y = l1HalfDist K y x := by
  classical
  rw [l1HalfDist_eq_sum K Finset.subset_union_left Finset.subset_union_right,
    l1HalfDist_eq_sum K Finset.subset_union_right Finset.subset_union_left]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun v _ ↦ abs_sub_comm _ _)

/-- Half-$\ell^1$ distance from a realization point `x` to vertex `v` equals `1 - x.1 v`. -/
theorem l1HalfDist_vertex_eq (x : K.Realization) (v : V) :
    l1HalfDist K x (K.vertex v) = 1 - x.val v := by
  classical
  let s : Finset V := insert v x.val.support
  have hx : x.val.support ⊆ s := Finset.subset_insert v _
  have hv : (K.vertex v).val.support ⊆ s := by
    rw [support_vertex]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)
  rw [l1HalfDist_eq_sum K hx hv]
  have hsum_s : ∑ w ∈ s, x.val w = 1 := by
    have h := Finset.sum_subset hx fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw
    simpa [Finsupp.sum] using h.symm.trans (Realization.sum_eq_one K x)
  have hsplit := (Finset.add_sum_erase s (fun w ↦ |x.val w - (K.vertex v).val w|)
    (Finset.mem_insert_self v _)).symm
  have hsplit_x : x.val v + ∑ w ∈ s.erase v, x.val w = 1 := by
    rw [Finset.add_sum_erase s (fun w ↦ x.val w) (Finset.mem_insert_self v _), hsum_s]
  have hrest : ∑ w ∈ s.erase v, |x.val w - (K.vertex v).val w| = ∑ w ∈ s.erase v, x.val w := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp [vertex_val, (Finset.mem_erase.mp hw).1.symm, abs_of_nonneg (Realization.nonneg K x w)]
  have hv_term : |x.val v - (K.vertex v).val v| = 1 - x.val v := by
    simp [vertex_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Realization.le_one K x v))]
  rw [hsplit, hrest, hv_term]; linarith

/-- Every realization point lies within half-$\ell^1$ distance $1$ of any vertex. -/
theorem l1HalfDist_vertex_le_one (x : K.Realization) (v : V) :
    l1HalfDist K x (K.vertex v) ≤ 1 := by
  rw [l1HalfDist_vertex_eq]; linarith [Realization.nonneg K x v]

/-- Half-$\ell^1$ distance between two vertices is $0$ if equal and $1$ if distinct. -/
@[simp]
theorem l1HalfDist_vertex_vertex [DecidableEq V] (u v : V) :
    l1HalfDist K (K.vertex u) (K.vertex v) = if u = v then 0 else 1 := by
  rw [l1HalfDist_vertex_eq, vertex_val, Finsupp.single_apply]
  simp only [eq_comm (a := v)]
  split_ifs <;> norm_num

/-- Each coordinate difference is bounded by `l1HalfDist`. -/
theorem abs_sub_le_l1HalfDist (x y : K.Realization) (w : V) :
    |x.val w - y.val w| ≤ l1HalfDist K x y := by
  classical
  let s : Finset V := insert w (x.val.support ∪ y.val.support)
  have hx : x.val.support ⊆ s := Finset.subset_union_left.trans (Finset.subset_insert w _)
  have hy : y.val.support ⊆ s := Finset.subset_union_right.trans (Finset.subset_insert w _)
  rw [l1HalfDist_eq_sum K hx hy]
  have hsum_x : ∑ v ∈ s, x.val v = 1 := by
    have h := Finset.sum_subset hx fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
    simpa [Finsupp.sum] using h.symm.trans (Realization.sum_eq_one K x)
  have hsum_y : ∑ v ∈ s, y.val v = 1 := by
    have h := Finset.sum_subset hy fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
    simpa [Finsupp.sum] using h.symm.trans (Realization.sum_eq_one K y)
  have hsum0 : ∑ v ∈ s, (x.val v - y.val v) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_x, hsum_y, sub_self]
  have hsplit : (x.val w - y.val w) + ∑ v ∈ s.erase w, (x.val v - y.val v) = 0 := by
    rwa [Finset.add_sum_erase s (fun v ↦ x.val v - y.val v) (Finset.mem_insert_self w _)]
  have hle_erase : |x.val w - y.val w| ≤ ∑ v ∈ s.erase w, |x.val v - y.val v| := by
    rw [show x.val w - y.val w = - ∑ v ∈ s.erase w, (x.val v - y.val v) by linarith, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsplit_abs := (Finset.add_sum_erase s (fun v ↦ |x.val v - y.val v|)
    (Finset.mem_insert_self w _)).symm
  linarith

/-- Predicate asserting that two realization points `x, y : K.Realization` lie in a common closed
simplex of `K`. -/
def SameSimplex (x y : K.Realization) : Prop :=
  ∃ σ ∈ K, (x.val.support : Set V) ⊆ σ ∧ (y.val.support : Set V) ⊆ σ

/-- Definitional unfolding of `AbstractSimplicialComplex.SameSimplex`. -/
lemma sameSimplex_def (x y : K.Realization) :
    SameSimplex K x y = (∃ σ ∈ K, (x.val.support : Set V) ⊆ σ ∧ (y.val.support : Set V) ⊆ σ) := rfl

/-- Over `[DecidableEq V]`, `x` and `y` lie in a common simplex iff
`x.1.support ∪ y.1.support ∈ K`. -/
theorem sameSimplex_iff_union_mem [DecidableEq V] {x y : K.Realization} :
    SameSimplex K x y ↔ x.val.support ∪ y.val.support ∈ K := by
  refine ⟨fun ⟨σ, hσ, hx, hy⟩ ↦ ?_, fun h ↦ ⟨_, h, Finset.subset_union_left,
    Finset.subset_union_right⟩⟩
  have hsub : x.val.support ∪ y.val.support ⊆ σ := Finset.union_subset hx hy
  have hne : (x.val.support ∪ y.val.support).Nonempty :=
    (K.isRelLowerSet_faces (support_mem K x)).1.mono Finset.subset_union_left
  exact K.isRelLowerSet_faces.mem_of_le hσ hsub hne

/-- `SameSimplex` is reflexive. -/
theorem sameSimplex_refl (x : K.Realization) : SameSimplex K x x :=
  ⟨x.val.support, support_mem K x, Set.Subset.rfl, Set.Subset.rfl⟩

/-- `SameSimplex` is symmetric. -/
theorem sameSimplex_symm {x y : K.Realization} (h : SameSimplex K x y) : SameSimplex K y x :=
  let ⟨σ, hσ, hx, hy⟩ := h; ⟨σ, hσ, hy, hx⟩

/-- A point `x` and any vertex `v` in its support lie in a common simplex. -/
theorem sameSimplex_vertex_of_mem_support {x : K.Realization} {v : V} (hv : v ∈ x.val.support) :
    SameSimplex K x (K.vertex v) :=
  ⟨x.val.support, support_mem K x, Set.Subset.rfl, by
    rw [support_vertex]; exact Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hv)⟩

/-- Adjacent vertices in `K.oneSkeleton` lie in a common simplex. -/
theorem sameSimplex_vertex_vertex_of_adj {u v : V} (h : K.oneSkeleton.Adj u v) :
    SameSimplex K (K.vertex u) (K.vertex v) := by
  classical
  rw [sameSimplex_iff_union_mem, support_vertex, support_vertex, Finset.singleton_union]
  exact ((PreAbstractSimplicialComplex.oneSkeleton_adj
    (K := K.toPreAbstractSimplicialComplex)).mp h).2

/-- A simplicial chain from `x` to `y` in `K.Realization` is a finite sequence of steps, each
staying within a single closed simplex of `K`. -/
inductive SimplexChain : K.Realization → K.Realization → Type _
  | nil (x : K.Realization) : SimplexChain x x
  | cons {x y z : K.Realization} (hxy : SameSimplex K x y) (c : SimplexChain y z) :
      SimplexChain x z

/-- Total piecewise-$\ell^1$ length of a `SimplexChain`. -/
noncomputable def SimplexChain.length : ∀ {x y : K.Realization}, SimplexChain K x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .cons (y := y) _ c => l1HalfDist K x y + c.length

/-- Length of a `SimplexChain` is nonnegative. -/
theorem SimplexChain.length_nonneg {x y : K.Realization} (c : SimplexChain K x y) :
    0 ≤ c.length := by
  induction c with
  | nil _ => exact le_rfl
  | cons _ c ih => exact add_nonneg (l1HalfDist_nonneg K _ _) ih

/-- Concatenation of two `SimplexChain`s. -/
def SimplexChain.append {x y z : K.Realization} :
    SimplexChain K x y → SimplexChain K y z → SimplexChain K x z
  | .nil _, c₂ => c₂
  | .cons h c₁, c₂ => SimplexChain.cons h (SimplexChain.append c₁ c₂)

/-- Concatenation adds chain lengths. -/
@[simp]
theorem SimplexChain.length_append {x y z : K.Realization}
    (c₁ : SimplexChain K x y) (c₂ : SimplexChain K y z) :
    (SimplexChain.append K c₁ c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | nil _ => simp [SimplexChain.append, length]
  | cons h c₁ ih => simp [SimplexChain.append, length, ih, add_assoc]

/-- Reversal of a `SimplexChain`. -/
def SimplexChain.reverse {x y : K.Realization} :
    SimplexChain K x y → SimplexChain K y x
  | .nil x => SimplexChain.nil x
  | .cons h c =>
      SimplexChain.append K (SimplexChain.reverse c)
        (SimplexChain.cons (sameSimplex_symm K h) (SimplexChain.nil _))

/-- Reversal preserves chain length. -/
@[simp]
theorem SimplexChain.length_reverse {x y : K.Realization} (c : SimplexChain K x y) :
    (SimplexChain.reverse K c).length = c.length := by
  induction c with
  | nil _ => simp [SimplexChain.reverse, length]
  | cons h c ih =>
    simp only [SimplexChain.reverse, SimplexChain.length_append, ih, length, add_zero,
      l1HalfDist_comm]
    ring

/-- Converts a `K.oneSkeleton.Walk u v` into a `SimplexChain` between vertices of length equal
to the walk length. -/
noncomputable def SimplexChain.ofWalk :
    ∀ {u v : V}, K.oneSkeleton.Walk u v → SimplexChain K (K.vertex u) (K.vertex v)
  | u, _, .nil => SimplexChain.nil (K.vertex u)
  | _, _, .cons hadj p =>
      SimplexChain.cons (sameSimplex_vertex_vertex_of_adj K hadj) (SimplexChain.ofWalk p)

/-- The `SimplexChain` induced by a walk in `K.oneSkeleton` has length `(p.length : ℝ)`. -/
@[simp]
theorem SimplexChain.length_ofWalk {u v : V} (p : K.oneSkeleton.Walk u v) :
    (SimplexChain.ofWalk K p).length = (p.length : ℝ) := by
  classical
  induction p with
  | nil => simp [ofWalk, length]
  | @cons a b c hadj p ih =>
    simp [ofWalk, length, ih, hadj.ne, add_comm]

/-- When `K.oneSkeleton` is connected, every pair of points in `K.Realization` is joined by a
`SimplexChain`. -/
theorem SimplexChain.exists_of_connected (hconn : K.oneSkeleton.Connected) (x y : K.Realization) :
    Nonempty (SimplexChain K x y) := by
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K y)).1
  obtain ⟨p⟩ := hconn u v
  exact ⟨SimplexChain.cons (sameSimplex_vertex_of_mem_support K hu)
    (SimplexChain.append K (SimplexChain.ofWalk K p)
      (SimplexChain.cons (sameSimplex_symm K (sameSimplex_vertex_of_mem_support K hv))
        (SimplexChain.nil _)))⟩

/-- Piecewise-$\ell^1$ path distance on `K.Realization`: infimum of lengths of `SimplexChain`s
joining `x` and `y`. -/
noncomputable def realDist (x y : K.Realization) : ℝ :=
  sInf {r : ℝ | ∃ c : SimplexChain K x y, c.length = r}

/-- Definitional unfolding of `AbstractSimplicialComplex.realDist`. -/
lemma realDist_def (x y : K.Realization) :
    realDist K x y = sInf {r : ℝ | ∃ c : SimplexChain K x y, c.length = r} := rfl

private lemma bddBelow_chainLengths (x y : K.Realization) :
    BddBelow {r : ℝ | ∃ c : SimplexChain K x y, c.length = r} :=
  ⟨0, fun _ ⟨c, hc⟩ ↦ hc ▸ c.length_nonneg⟩

/-- `realDist` is bounded above by the length of any `SimplexChain`. -/
theorem realDist_le_length {x y : K.Realization} (c : SimplexChain K x y) :
    realDist K x y ≤ c.length :=
  csInf_le (bddBelow_chainLengths K x y) ⟨c, rfl⟩

/-- `realDist` between two points in a common simplex is at most `l1HalfDist`. -/
theorem realDist_le_l1HalfDist_of_sameSimplex {x y : K.Realization} (h : SameSimplex K x y) :
    realDist K x y ≤ l1HalfDist K x y := by
  have hc := realDist_le_length K (SimplexChain.cons h (SimplexChain.nil _))
  simpa [SimplexChain.length] using hc

/-- `realDist` is nonnegative. -/
theorem realDist_nonneg (x y : K.Realization) : 0 ≤ realDist K x y :=
  Real.sInf_nonneg fun _ ⟨c, hc⟩ ↦ hc ▸ c.length_nonneg

/-- `realDist` from a point to itself is zero. -/
@[simp]
theorem realDist_self (x : K.Realization) : realDist K x x = 0 :=
  le_antisymm (by simpa [SimplexChain.length] using realDist_le_length K (SimplexChain.nil x))
    (realDist_nonneg K x x)

/-- `realDist` is symmetric. -/
theorem realDist_comm (x y : K.Realization) : realDist K x y = realDist K y x := by
  have hset : {r : ℝ | ∃ c : SimplexChain K x y, c.length = r} =
      {r : ℝ | ∃ c : SimplexChain K y x, c.length = r} := by
    ext r
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨SimplexChain.reverse K c, by simpa using hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨SimplexChain.reverse K c, by simpa using hc⟩⟩
  rw [realDist_def, realDist_def, hset]

/-- Triangle inequality for `realDist` when `K.oneSkeleton` is connected. -/
theorem realDist_triangle (hconn : K.oneSkeleton.Connected) (x y z : K.Realization) :
    realDist K x z ≤ realDist K x y + realDist K y z := by
  obtain ⟨c₁₀⟩ := SimplexChain.exists_of_connected K hconn x y
  obtain ⟨c₂₀⟩ := SimplexChain.exists_of_connected K hconn y z
  have h1 : ∀ c₂ : SimplexChain K y z, realDist K x z - c₂.length ≤ realDist K x y := fun c₂ ↦ by
    rw [realDist_def K x y]
    refine le_csInf ⟨c₁₀.length, c₁₀, rfl⟩ ?_
    rintro _ ⟨c₁, rfl⟩
    have hle := (realDist_le_length K (SimplexChain.append K c₁ c₂)).trans_eq
      (SimplexChain.length_append K c₁ c₂)
    linarith
  rw [← sub_le_iff_le_add', realDist_def K y z]
  refine le_csInf ⟨c₂₀.length, c₂₀, rfl⟩ ?_
  rintro _ ⟨c₂, rfl⟩
  linarith [h1 c₂]

/-- Coordinate difference is bounded by `realDist` when `K.oneSkeleton` is connected. -/
theorem abs_sub_le_realDist (hconn : K.oneSkeleton.Connected) (x y : K.Realization) (w : V) :
    |x.val w - y.val w| ≤ realDist K x y := by
  obtain ⟨c₀⟩ := SimplexChain.exists_of_connected K hconn x y
  refine le_csInf ⟨c₀.length, c₀, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  clear c₀
  induction c with
  | nil _ => simp [SimplexChain.length]
  | @cons a b e hab c ih =>
    have h1 : |a.val w - b.val w| ≤ l1HalfDist K a b := abs_sub_le_l1HalfDist K a b w
    have htri : |a.val w - e.val w| ≤ |a.val w - b.val w| + |b.val w - e.val w| := abs_sub_le _ _ _
    simp only [SimplexChain.length]
    linarith

/-- On a connected `1`-skeleton, `realDist K x y = 0` iff `x = y`. -/
theorem realDist_eq_zero_iff (hconn : K.oneSkeleton.Connected) {x y : K.Realization} :
    realDist K x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ Subtype.ext (Finsupp.ext fun w ↦ ?_), fun h ↦ by subst h; simp⟩
  have hle := abs_sub_le_realDist K hconn x y w
  rw [h0] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private noncomputable def graphDistTest (u : V) (x : K.Realization) : ℝ :=
  x.val.sum (fun v r ↦ r * (K.oneSkeleton.dist u v : ℝ))

private lemma abs_graphDistTest_sub_le_l1HalfDist (hconn : K.oneSkeleton.Connected) (u : V)
    {x y : K.Realization} (h : SameSimplex K x y) :
    |graphDistTest K u x - graphDistTest K u y| ≤ l1HalfDist K x y := by
  classical
  obtain ⟨σ, hσ, hxσ, hyσ⟩ := h
  let dvals : Finset ℕ := σ.image (fun v ↦ K.oneSkeleton.dist u v)
  have hd_ne : dvals.Nonempty := (K.isRelLowerSet_faces hσ).1.image _
  let m : ℕ := dvals.min' hd_ne
  let M : ℕ := dvals.max' hd_ne
  obtain ⟨vm, hvmσ, hvm⟩ := Finset.mem_image.mp (Finset.min'_mem dvals hd_ne)
  obtain ⟨vM, hvMσ, hvM⟩ := Finset.mem_image.mp (Finset.max'_mem dvals hd_ne)
  have hdist_mm : K.oneSkeleton.dist vm vM ≤ 1 := by
    by_cases heq : vm = vM
    · subst heq; simp
    · have hadj : K.oneSkeleton.Adj vm vM := by
        change K.toPreAbstractSimplicialComplex.oneSkeleton.Adj vm vM
        rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
        refine ⟨heq, K.isRelLowerSet_faces.mem_of_le hσ ?_ (Finset.insert_nonempty _ _)⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hvmσ
        · rw [Finset.mem_singleton.mp hz]; exact hvMσ
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have hM_le : M ≤ m + 1 := by
    have htri := hconn.dist_triangle (u := u) (v := vm) (w := vM)
    omega
  let c : ℝ := ((m : ℝ) + (M : ℝ)) / 2
  have hc_bound : ∀ v ∈ σ, |(K.oneSkeleton.dist u v : ℝ) - c| ≤ 1 / 2 := fun v hv ↦ by
    have h1 : (m : ℝ) ≤ K.oneSkeleton.dist u v :=
      Nat.cast_le.mpr (Finset.min'_le dvals _ (Finset.mem_image_of_mem _ hv))
    have h2 : (K.oneSkeleton.dist u v : ℝ) ≤ M :=
      Nat.cast_le.mpr (Finset.le_max' dvals _ (Finset.mem_image_of_mem _ hv))
    have h3 : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hM_le
    exact abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hsub_x : x.val.support ⊆ σ := Finset.coe_subset.mp hxσ
  have hsub_y : y.val.support ⊆ σ := Finset.coe_subset.mp hyσ
  have hx_sum : ∑ v ∈ σ, x.val v = 1 := by
    have h := Finset.sum_subset hsub_x fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
    simpa [Finsupp.sum] using h.symm.trans (Realization.sum_eq_one K x)
  have hy_sum : ∑ v ∈ σ, y.val v = 1 := by
    have h := Finset.sum_subset hsub_y fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
    simpa [Finsupp.sum] using h.symm.trans (Realization.sum_eq_one K y)
  have hfx : graphDistTest K u x = ∑ v ∈ σ, x.val v * (K.oneSkeleton.dist u v : ℝ) := by
    rw [graphDistTest, Finsupp.sum]
    exact Finset.sum_subset hsub_x fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv]
  have hfy : graphDistTest K u y = ∑ v ∈ σ, y.val v * (K.oneSkeleton.dist u v : ℝ) := by
    rw [graphDistTest, Finsupp.sum]
    exact Finset.sum_subset hsub_y fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv]
  have hdiff : graphDistTest K u x - graphDistTest K u y =
      ∑ v ∈ σ, (x.val v - y.val v) * ((K.oneSkeleton.dist u v : ℝ) - c) := by
    rw [hfx, hfy, ← Finset.sum_sub_distrib]
    have hzero : ∑ v ∈ σ, (x.val v - y.val v) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hx_sum, hy_sum, sub_self, zero_mul]
    rw [← sub_zero (∑ v ∈ σ, (x.val v * (K.oneSkeleton.dist u v : ℝ) -
      y.val v * (K.oneSkeleton.dist u v : ℝ))), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hdiff, l1HalfDist_eq_sum K hsub_x hsub_y, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hc_bound v hv) (abs_nonneg _)

private lemma abs_graphDistTest_sub_le_realDist (hconn : K.oneSkeleton.Connected) (u : V)
    (x y : K.Realization) :
    |graphDistTest K u x - graphDistTest K u y| ≤ realDist K x y := by
  obtain ⟨c₀⟩ := SimplexChain.exists_of_connected K hconn x y
  refine le_csInf ⟨c₀.length, c₀, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩; clear c₀
  induction c with
  | nil _ => simp [SimplexChain.length]
  | @cons a b e hab c ih =>
    have h1 := abs_graphDistTest_sub_le_l1HalfDist K hconn u hab
    have htri := abs_sub_le (graphDistTest K u a) (graphDistTest K u b) (graphDistTest K u e)
    simp only [SimplexChain.length]; linarith

/-- Exact vertex isometry: `realDist` between vertices equals `K.oneSkeleton.dist` when
`K.oneSkeleton` is connected. -/
theorem realDist_vertex (hconn : K.oneSkeleton.Connected) (u v : V) :
    realDist K (K.vertex u) (K.vertex v) = (K.oneSkeleton.dist u v : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hle := realDist_le_length K (SimplexChain.ofWalk K p)
    simpa [hp] using hle
  · have htest := abs_graphDistTest_sub_le_realDist K hconn u (K.vertex u) (K.vertex v)
    have h0 : graphDistTest K u (K.vertex u) = 0 := by simp [graphDistTest]
    have hv : graphDistTest K u (K.vertex v) = (K.oneSkeleton.dist u v : ℝ) := by
      simp [graphDistTest]
    rw [h0, hv, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at htest
    exact htest

end L1AndChains

/-! ### 3. `MetricSpace`, Quasi-Isometry to `1`-Skeleton, Rough Geodesicity, Hyperbolicity -/

section MetricStructure

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- Explicit `MetricSpace` structure on `K.SimplicialMetric` for a complex with connected
`1`-skeleton. -/
@[instance_reducible]
noncomputable def metricSpaceSimplicialMetric (hconn : K.oneSkeleton.Connected) :
    MetricSpace K.SimplicialMetric where
  dist x y := realDist K x.toRealization y.toRealization
  dist_self x := realDist_self K x.toRealization
  dist_comm x y := realDist_comm K x.toRealization y.toRealization
  dist_triangle x y z := realDist_triangle K hconn x.toRealization y.toRealization z.toRealization
  eq_of_dist_eq_zero h :=
    SimplicialMetric.ext ((realDist_eq_zero_iff K hconn).mp h)

/-- Canonical `MetricSpace` instance on `K.SimplicialMetric` under
`[Fact K.oneSkeleton.Connected]`. -/
noncomputable instance instMetricSpaceSimplicialMetric [hconn : Fact K.oneSkeleton.Connected] :
    MetricSpace K.SimplicialMetric :=
  metricSpaceSimplicialMetric K hconn.out

/-- Distance in `K.SimplicialMetric` evaluates `realDist K` on underlying realization points. -/
@[simp, grind =]
theorem dist_simplicialMetric [Fact K.oneSkeleton.Connected] (x y : K.SimplicialMetric) :
    dist x y = realDist K x.toRealization y.toRealization := rfl

/-- Exact vertex isometry: distance between vertices in `K.SimplicialMetric` equals the
`1`-skeleton graph distance `(K.oneSkeleton.dist u v : ℝ)`. -/
theorem dist_vertex [hconn : Fact K.oneSkeleton.Connected] (u v : V) :
    dist (SimplicialMetric.vertex K u) (SimplicialMetric.vertex K v) =
      (K.oneSkeleton.dist u v : ℝ) :=
  realDist_vertex K hconn.out u v

/-- Coordinate evaluation is $1$-Lipschitz on `K.SimplicialMetric`. -/
theorem abs_sub_le_dist [hconn : Fact K.oneSkeleton.Connected]
    (x y : K.SimplicialMetric) (w : V) :
    |x.toRealization.val w - y.toRealization.val w| ≤ dist x y :=
  abs_sub_le_realDist K hconn.out x.toRealization y.toRealization w

/-- Points lying in a common simplex have distance at most `l1HalfDist`. -/
theorem dist_le_l1HalfDist_of_sameSimplex [Fact K.oneSkeleton.Connected]
    {x y : K.SimplicialMetric} (h : SameSimplex K x.toRealization y.toRealization) :
    dist x y ≤ l1HalfDist K x.toRealization y.toRealization :=
  realDist_le_l1HalfDist_of_sameSimplex K h

/-- Distance from `x` to a vertex `v` in its barycentric support is at most `1`. -/
theorem dist_vertex_le_of_mem_support [Fact K.oneSkeleton.Connected]
    (x : K.SimplicialMetric) {v : V} (hv : v ∈ x.toRealization.val.support) :
    dist x (SimplicialMetric.vertex K v) ≤ 1 :=
  (dist_le_l1HalfDist_of_sameSimplex K (sameSimplex_vertex_of_mem_support K hv)).trans
    (l1HalfDist_vertex_le_one K x.toRealization v)

/-- Every point of `K.SimplicialMetric` lies within distance $1$ of a vertex in its support. -/
theorem exists_vertex_dist_le_one [Fact K.oneSkeleton.Connected] (x : K.SimplicialMetric) :
    ∃ v ∈ x.toRealization.val.support, dist x (SimplicialMetric.vertex K v) ≤ 1 := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K x.toRealization)).1
  exact ⟨v, hv, dist_vertex_le_of_mem_support K x hv⟩

/-- Vertex inclusion `K.oneSkeleton.WithGraphDist → K.SimplicialMetric` is an exact isometry. -/
theorem isometry_withGraphDist_to_simplicialMetric [Fact K.oneSkeleton.Connected] :
    Isometry (fun w : K.oneSkeleton.WithGraphDist ↦ SimplicialMetric.vertex K w.toVert) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [dist_vertex, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]

/-- Vertex inclusion `K.oneSkeleton.WithGraphDist → K.SimplicialMetric` is a
$(1, 1)$-quasi-isometry. -/
theorem isQuasiIsometry_withGraphDist_to_simplicialMetric [Fact K.oneSkeleton.Connected] :
    Metric.IsQuasiIsometry (1 : ℝ) 1
      (fun w : K.oneSkeleton.WithGraphDist ↦ SimplicialMetric.vertex K w.toVert) := by
  refine ⟨(isometry_withGraphDist_to_simplicialMetric K).isQuasiIsometricEmbedding.mono
    le_rfl zero_le_one, fun x ↦ ?_⟩
  obtain ⟨v, _, hv⟩ := exists_vertex_dist_le_one K x
  exact ⟨.ofVert v, by simpa [dist_comm] using hv⟩

/-- Canonical projection `K.SimplicialMetric → K.oneSkeleton.WithGraphDist` picking an active
vertex in the barycentric support of `x`. -/
noncomputable def toWithGraphDist (x : K.SimplicialMetric) : K.oneSkeleton.WithGraphDist :=
  .ofVert (K.isRelLowerSet_faces (support_mem K x.toRealization)).1.choose

/-- Chosen vertex `(toWithGraphDist K x).toVert` lies in `x.toRealization.1.support`. -/
theorem toWithGraphDist_mem_support (x : K.SimplicialMetric) :
    (toWithGraphDist K x).toVert ∈ x.toRealization.val.support :=
  (K.isRelLowerSet_faces (support_mem K x.toRealization)).1.choose_spec

/-- Projection `toWithGraphDist` evaluates to `v` on `SimplicialMetric.vertex K v`. -/
@[simp]
theorem toWithGraphDist_vertex (v : V) :
    toWithGraphDist K (SimplicialMetric.vertex K v) = .ofVert v := by
  apply SimpleGraph.WithGraphDist.ext
  have hmem := toWithGraphDist_mem_support K (SimplicialMetric.vertex K v)
  rw [SimplicialMetric.toRealization_vertex, support_vertex, Finset.mem_singleton] at hmem
  exact hmem

/-- Every point `x` lies within distance $1$ of
`SimplicialMetric.vertex K (toWithGraphDist K x).toVert`. -/
theorem dist_vertex_toWithGraphDist_le_one [Fact K.oneSkeleton.Connected]
    (x : K.SimplicialMetric) :
    dist x (SimplicialMetric.vertex K (toWithGraphDist K x).toVert) ≤ 1 :=
  dist_vertex_le_of_mem_support K x (toWithGraphDist_mem_support K x)

/-- Canonical projection `toWithGraphDist K : K.SimplicialMetric → K.oneSkeleton.WithGraphDist`
is a $(1, 2)$-quasi-isometry. -/
theorem isQuasiIsometry_toWithGraphDist [Fact K.oneSkeleton.Connected] :
    Metric.IsQuasiIsometry (1 : ℝ) 2 (toWithGraphDist K) := by
  refine ⟨⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, fun w ↦
    ⟨SimplicialMetric.vertex K w.toVert, by simp⟩⟩
  have hdx := dist_vertex_toWithGraphDist_le_one K x
  have hdy := dist_vertex_toWithGraphDist_le_one K y
  have hiso : dist (toWithGraphDist K x) (toWithGraphDist K y) =
      dist (SimplicialMetric.vertex K (toWithGraphDist K x).toVert)
        (SimplicialMetric.vertex K (toWithGraphDist K y).toVert) := by
    rw [dist_vertex, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  rw [inv_one, one_mul, hiso]
  have h1 := dist_triangle4 (SimplicialMetric.vertex K (toWithGraphDist K x).toVert) x y
    (SimplicialMetric.vertex K (toWithGraphDist K y).toVert)
  have h2 := dist_triangle4 x (SimplicialMetric.vertex K (toWithGraphDist K x).toVert)
    (SimplicialMetric.vertex K (toWithGraphDist K y).toVert) y
  rw [dist_comm (SimplicialMetric.vertex K (toWithGraphDist K x).toVert) x] at h1
  rw [dist_comm (SimplicialMetric.vertex K (toWithGraphDist K y).toVert) y] at h2
  exact ⟨by linarith, by linarith⟩

/-- `K.SimplicialMetric` is quasi-isometric to `K.oneSkeleton.WithGraphDist`. -/
theorem isQuasiIsometric_simplicialMetric_withGraphDist [Fact K.oneSkeleton.Connected] :
    Metric.IsQuasiIsometric K.SimplicialMetric K.oneSkeleton.WithGraphDist :=
  (isQuasiIsometry_toWithGraphDist K).isQuasiIsometric

private lemma dist_getVert_add_le' (hconn : K.oneSkeleton.Connected) {u v : V}
    (p : K.oneSkeleton.Walk u v) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ p.length → K.oneSkeleton.dist (p.getVert i) (p.getVert (i + k)) ≤ k
  | 0, _ => by simp
  | k + 1, hik => by
    have hadj : K.oneSkeleton.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) :=
      p.adj_getVert_succ (by omega)
    have htri := hconn.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    have h1 : K.oneSkeleton.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have ih := dist_getVert_add_le' hconn p i k (by omega)
    rw [← Nat.add_assoc]; omega

/-- `K.SimplicialMetric` is $4$-roughly geodesic whenever `K.oneSkeleton` is connected. -/
theorem isRoughlyGeodesicWith_four_simplicialMetric [hconn : Fact K.oneSkeleton.Connected] :
    Metric.IsRoughlyGeodesicWith 4 K.SimplicialMetric := by
  refine Metric.isRoughlyGeodesicWith_iff.mpr ⟨by norm_num, fun x y ↦ ?_⟩
  obtain ⟨u, _, hxu⟩ := exists_vertex_dist_le_one K x
  obtain ⟨v, _, hyv⟩ := exists_vertex_dist_le_one K y
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist u v
  let N : ℕ := p.length + 2
  let γ : ℕ → K.SimplicialMetric := fun k ↦
    if k = 0 then x
    else if k ≤ p.length + 1 then SimplicialMetric.vertex K (p.getVert (k - 1))
    else y
  have hγ0 : γ 0 = x := rfl
  have hγN : γ N = y := by
    have h1 : N ≠ 0 := by omega
    have h2 : ¬ (N ≤ p.length + 1) := by omega
    simp [γ, h1, h2]
  have hwalk_eq : ∀ {a b : ℕ}, a ≤ b → b ≤ p.length →
      dist (SimplicialMetric.vertex K (p.getVert a))
        (SimplicialMetric.vertex K (p.getVert b)) = ((b - a : ℕ) : ℝ) := fun {a b} hab hb ↦ by
    rw [dist_vertex]
    have h0a : K.oneSkeleton.dist u (p.getVert a) ≤ a := by
      simpa [p.getVert_zero] using
        dist_getVert_add_le' K hconn.out p 0 a (by simpa using hab.trans hb)
    have hab' : K.oneSkeleton.dist (p.getVert a) (p.getVert b) ≤ b - a := by
      simpa [Nat.add_sub_of_le hab] using dist_getVert_add_le' K hconn.out p a (b - a) (by omega)
    have hbN : K.oneSkeleton.dist (p.getVert b) v ≤ p.length - b := by
      simpa [Nat.add_sub_of_le hb, p.getVert_length] using
        dist_getVert_add_le' K hconn.out p b (p.length - b) (by omega)
    have ht1 := hconn.out.dist_triangle (u := u) (v := p.getVert a) (w := v)
    have ht2 := hconn.out.dist_triangle (u := p.getVert a) (v := p.getVert b) (w := v)
    have heq : K.oneSkeleton.dist (p.getVert a) (p.getVert b) = b - a := by omega
    rw [heq]
  have hNcast : (N : ℝ) = (p.length : ℝ) + 2 := by dsimp [N]; push_cast; ring
  refine ⟨N, γ, hγ0, hγN, fun i j hij hjN ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · simp
    · by_cases hj_mid : j ≤ p.length + 1
      · have hγj : γ j = SimplicialMetric.vertex K (p.getVert (j - 1)) := by
          simp [γ, hj_pos.ne', hj_mid]
        rw [hγ0, hγj]
        have hstep := hwalk_eq (Nat.zero_le (j - 1)) (by omega)
        rw [p.getVert_zero, Nat.sub_zero] at hstep
        have htri1 := dist_triangle x (SimplicialMetric.vertex K u)
          (SimplicialMetric.vertex K (p.getVert (j - 1)))
        have htri2 := dist_triangle (SimplicialMetric.vertex K u) x
          (SimplicialMetric.vertex K (p.getVert (j - 1)))
        rw [dist_comm (SimplicialMetric.vertex K u) x] at htri2
        rw [hstep, show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 from by
          exact_mod_cast Nat.cast_sub hj_pos] at htri1 htri2
        rw [Nat.cast_zero, sub_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · obtain rfl : j = N := by omega
        rw [hγ0, hγN, Nat.cast_zero, sub_zero, hNcast]
        have huv := hwalk_eq (Nat.zero_le p.length) le_rfl
        rw [p.getVert_zero, p.getVert_length, Nat.sub_zero] at huv
        have htri1 := dist_triangle4 x (SimplicialMetric.vertex K u)
          (SimplicialMetric.vertex K v) y
        have htri2 := dist_triangle4 (SimplicialMetric.vertex K u) x y
          (SimplicialMetric.vertex K v)
        rw [dist_comm (SimplicialMetric.vertex K u) x] at htri2
        rw [dist_comm (SimplicialMetric.vertex K v) y] at htri1
        rw [huv] at htri1 htri2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  · by_cases hj_mid : j ≤ p.length + 1
    · have hγi : γ i = SimplicialMetric.vertex K (p.getVert (i - 1)) := by
        simp [γ, hi_pos.ne', hij.trans hj_mid]
      have hγj : γ j = SimplicialMetric.vertex K (p.getVert (j - 1)) := by
        simp [γ, (hi_pos.trans_le hij).ne', hj_mid]
      rw [hγi, hγj, hwalk_eq (by omega) (by omega),
        show ((j - 1 - (i - 1) : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) by
          rw [show j - 1 - (i - 1) = j - i by omega, Nat.cast_sub hij],
        sub_self, abs_zero]
      norm_num
    · obtain rfl : j = N := by omega
      rw [hγN]
      by_cases hi_mid : i ≤ p.length + 1
      · have hγi : γ i = SimplicialMetric.vertex K (p.getVert (i - 1)) := by
          simp [γ, hi_pos.ne', hi_mid]
        rw [hγi]
        have hstep := hwalk_eq (by omega : i - 1 ≤ p.length) le_rfl
        rw [p.getVert_length] at hstep
        have htri1 := dist_triangle (SimplicialMetric.vertex K (p.getVert (i - 1)))
          (SimplicialMetric.vertex K v) y
        have htri2 := dist_triangle (SimplicialMetric.vertex K (p.getVert (i - 1))) y
          (SimplicialMetric.vertex K v)
        rw [dist_comm (SimplicialMetric.vertex K v) y] at htri1
        have hcast : ((p.length - (i - 1) : ℕ) : ℝ) = (p.length : ℝ) + 1 - (i : ℝ) := by
          rw [Nat.cast_sub (by omega : i - 1 ≤ p.length), Nat.cast_sub hi_pos]
          push_cast; ring
        rw [hstep, hcast] at htri1 htri2
        rw [hNcast]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · obtain rfl : i = N := by omega
        rw [hγN, dist_self, sub_self, sub_zero, abs_zero]; norm_num

/-- `K.SimplicialMetric` is roughly geodesic whenever `K.oneSkeleton` is connected. -/
instance instIsRoughlyGeodesicSimplicialMetric [Fact K.oneSkeleton.Connected] :
    Metric.IsRoughlyGeodesic K.SimplicialMetric :=
  (isRoughlyGeodesicWith_four_simplicialMetric K).isRoughlyGeodesic

/-- `K.SimplicialMetric` is Gromov hyperbolic whenever `K.oneSkeleton.WithGraphDist` is
Gromov hyperbolic. -/
instance instIsGromovHyperbolicSimplicialMetric [Fact K.oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist] :
    Metric.IsGromovHyperbolic K.SimplicialMetric := by
  have hrie : Metric.IsRoughIsometricEmbedding 2 (toWithGraphDist K) :=
    (isQuasiIsometry_toWithGraphDist K).isQuasiIsometricEmbedding
  exact hrie.isGromovHyperbolic

end MetricStructure

/-! ### 4. Weak-Topology Coincidence and `ProperSpace` under Finite Vertex Stars -/

section TopologyAndProper

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- The canonical map `SimplicialMetric.ofRealization : K.Realization → K.SimplicialMetric` is
always continuous from the weak topology. -/
theorem continuous_ofRealization [Fact K.oneSkeleton.Connected] :
    Continuous (SimplicialMetric.ofRealization (K := K)) := by
  classical
  rw [continuous_iff_faceInclusion]
  intro σ
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let n : ℕ := σ.val.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (K.isRelLowerSet_faces σ.property).1
  let δ : ℝ := ε / (n : ℝ)
  have hδ : 0 < δ := div_pos hε hn_pos
  have hcoord : ∀ v ∈ σ.val, ∀ᶠ y in 𝓝 x, |y.val v - x.val v| < δ := fun v _ ↦ by
    have hc : Continuous (fun z : StandardSimplex σ.val ↦ z.val v) :=
      (continuous_apply v).comp continuous_induced_dom
    exact hc.continuousAt.tendsto (Metric.ball_mem_nhds _ hδ)
  filter_upwards [(Finset.eventually_all σ.val).mpr hcoord] with y hy
  have hy_sub : (K.faceInclusion σ y).val.support ⊆ σ.val := by
    rw [faceInclusion_val]; exact StandardSimplex.support_subset y
  have hx_sub : (K.faceInclusion σ x).val.support ⊆ σ.val := by
    rw [faceInclusion_val]; exact StandardSimplex.support_subset x
  have hsame : SameSimplex K (K.faceInclusion σ y) (K.faceInclusion σ x) :=
    ⟨σ.val, σ.property, Finset.coe_subset.mpr hy_sub, Finset.coe_subset.mpr hx_sub⟩
  have hle := dist_le_l1HalfDist_of_sameSimplex K hsame
  change dist (SimplicialMetric.ofRealization (K.faceInclusion σ y))
    (SimplicialMetric.ofRealization (K.faceInclusion σ x)) < ε
  have hsum : l1HalfDist K (K.faceInclusion σ y) (K.faceInclusion σ x) =
      (1 / 2 : ℝ) * ∑ v ∈ σ.val, |y.val v - x.val v| := by
    rw [l1HalfDist_eq_sum K hy_sub hx_sub]
    simp [faceInclusion_val]
  have hlt_sum : ∑ v ∈ σ.val, |y.val v - x.val v| < ∑ _v ∈ σ.val, δ :=
    Finset.sum_lt_sum_of_nonempty (K.isRelLowerSet_faces σ.property).1 fun v hv ↦ hy v hv
  have hsum_val : ∑ _v ∈ σ.val, δ = ε := by
    rw [Finset.sum_const, nsmul_eq_mul, show σ.val.card = n from rfl, mul_div_cancel₀ _ hn_pos.ne']
  rw [hsum_val] at hlt_sum
  exact hle.trans_lt (by rw [hsum]; linarith)

/-- When every vertex of `K` has finite closed star, `SimplicialMetric.toRealization` is
continuous. -/
theorem continuous_toRealization_of_finite_vertex_stars [DecidableEq V]
    [Fact K.oneSkeleton.Connected]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite) :
    Continuous (SimplicialMetric.toRealization (K := K)) := by
  rw [(K.isEmbedding_realization_coe_of_finite_vertex_stars hfin).continuous_iff]
  refine continuous_pi fun v ↦ Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub_le_dist K y x v).trans_lt hy

/-- Under finite vertex stars, the weak topology on `K.Realization` coincides with the
piecewise-$\ell^1$ metric topology on `K.SimplicialMetric`. -/
noncomputable def simplicialMetricHomeomorph [DecidableEq V] [Fact K.oneSkeleton.Connected]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite) :
    K.Realization ≃ₜ K.SimplicialMetric where
  toEquiv := (SimplicialMetric.toRealizationEquiv K).symm
  continuous_toFun := continuous_ofRealization K
  continuous_invFun := continuous_toRealization_of_finite_vertex_stars K hfin

@[simp]
theorem simplicialMetricHomeomorph_apply [DecidableEq V] [Fact K.oneSkeleton.Connected]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite)
    (x : K.Realization) :
    K.simplicialMetricHomeomorph hfin x = SimplicialMetric.ofRealization x := rfl

@[simp]
theorem simplicialMetricHomeomorph_symm_apply [DecidableEq V] [Fact K.oneSkeleton.Connected]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite)
    (x : K.SimplicialMetric) :
    (K.simplicialMetricHomeomorph hfin).symm x = x.toRealization := rfl

/-- Finite vertex stars imply local finiteness of `K.oneSkeleton`. -/
@[instance_reducible]
noncomputable def oneSkeletonLocallyFiniteOfFiniteVertexStars [DecidableEq V]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite) :
    K.oneSkeleton.LocallyFinite := fun v ↦ by
  have himg : (fun w : V ↦ ({w} : Finset V)) '' {w : V | K.oneSkeleton.Adj v w} ⊆
      (PreAbstractSimplicialComplex.closedStar
        K.toPreAbstractSimplicialComplex {v}).faces := by
    rintro _ ⟨w, hw, rfl⟩
    change K.toPreAbstractSimplicialComplex.oneSkeleton.Adj v w at hw
    have hadj := (PreAbstractSimplicialComplex.oneSkeleton_adj
      (K := K.toPreAbstractSimplicialComplex)).mp hw
    refine PreAbstractSimplicialComplex.mem_closedStar.mpr
      ⟨K.isRelLowerSet_faces.mem_of_le hadj.2 (by simp) (Finset.singleton_nonempty w), ?_⟩
    simpa [Finset.insert_eq_of_mem, Finset.pair_comm] using hadj.2
  have hfin_set : {w : V | K.oneSkeleton.Adj v w}.Finite :=
    ((hfin v).subset himg).of_finite_image
      fun _ _ _ _ h ↦ Finset.singleton_injective h
  exact hfin_set.fintype

/-- Locally finite `1`-skeleton implies finite closed stars. -/
theorem finite_faces_closedStar_of_locallyFinite [DecidableEq V]
    [K.oneSkeleton.LocallyFinite] (v : V) :
    (PreAbstractSimplicialComplex.closedStar
      K.toPreAbstractSimplicialComplex {v}).faces.Finite := by
  let S : Finset V := insert v (K.oneSkeleton.neighborFinset v)
  refine S.powerset.finite_toSet.subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  have hmem := (PreAbstractSimplicialComplex.mem_closedStar.mp hσ).2
  intro w hw
  by_cases hwv : w = v
  · subst hwv; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [SimpleGraph.mem_neighborFinset]
    change K.toPreAbstractSimplicialComplex.oneSkeleton.Adj v w
    rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
    refine ⟨Ne.symm hwv, K.isRelLowerSet_faces.mem_of_le hmem ?_ (Finset.insert_nonempty _ _)⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_union_left _ hw

/-- Finite closed stars are equivalent to local finiteness of `K.oneSkeleton`. -/
theorem forall_finite_faces_closedStar_iff_locallyFinite [DecidableEq V] :
    (∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite) ↔
      Nonempty K.oneSkeleton.LocallyFinite :=
  ⟨fun h ↦ ⟨oneSkeletonLocallyFiniteOfFiniteVertexStars K h⟩,
    fun ⟨_⟩ v ↦ finite_faces_closedStar_of_locallyFinite K v⟩

private lemma finite_graphBall_of_locallyFinite [K.oneSkeleton.LocallyFinite]
    (u : V) : ∀ n : ℕ, {v : V | K.oneSkeleton.Reachable u v ∧ K.oneSkeleton.dist u v ≤ n}.Finite
  | 0 => (Set.finite_singleton u).subset fun _ ⟨hr, h0⟩ ↦ (hr.dist_eq_zero_iff.mp (by omega)).symm
  | n + 1 => by
    have ih := finite_graphBall_of_locallyFinite u n
    refine (ih.union (ih.biUnion fun w _ ↦ Set.toFinite (K.oneSkeleton.neighborSet w))).subset ?_
    intro v ⟨hr, hv⟩
    by_cases hle : K.oneSkeleton.dist u v ≤ n
    · exact Or.inl ⟨hr, hle⟩
    · have hdist : K.oneSkeleton.dist u v = n + 1 := by omega
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hp_len : p.length = n + 1 := hp.trans hdist
      cases hrev : p.reverse with
      | nil =>
        have h0 : p.length = 0 := by
          simpa [SimpleGraph.Walk.length_reverse] using congrArg SimpleGraph.Walk.length hrev
        omega
      | @cons _ w _ hadj q =>
        have hq_len : q.length = n := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          omega
        exact Or.inr (Set.mem_biUnion ⟨⟨q.reverse⟩, by
          simpa [hq_len] using K.oneSkeleton.dist_le q.reverse⟩ hadj.symm)

/-- When `K.oneSkeleton` is connected and locally finite, `K.SimplicialMetric` is a proper
metric space (`ProperSpace`). -/
theorem properSpace_simplicialMetric_of_locallyFinite [Fact K.oneSkeleton.Connected]
    [K.oneSkeleton.LocallyFinite] : ProperSpace K.SimplicialMetric := by
  refine ⟨fun x₀ r ↦ ?_⟩
  obtain ⟨u₀, _, hxu₀⟩ := exists_vertex_dist_le_one K x₀
  let N : ℕ := ⌈max r 0 + 2⌉₊
  let S : Set V := {v : V | K.oneSkeleton.dist u₀ v ≤ N}
  have hSfin : S.Finite :=
    (finite_graphBall_of_locallyFinite K u₀ N).subset
      fun v hv ↦ ⟨‹Fact K.oneSkeleton.Connected›.out u₀ v, hv⟩
  let L : PreAbstractSimplicialComplex V :=
    { faces := {σ ∈ K.faces | (σ : Set V) ⊆ S}
      isRelLowerSet_faces := fun {σ} ⟨hσK, hσS⟩ ↦
        ⟨(K.isRelLowerSet_faces hσK).1, fun {τ} hτσ hτ ↦
          ⟨K.isRelLowerSet_faces.mem_of_le hσK hτσ hτ, (Finset.coe_subset.mpr hτσ).trans hσS⟩⟩ }
  have hLK : L ≤ K.toPreAbstractSimplicialComplex := fun _ hσ ↦ hσ.1
  have hLfin : L.faces.Finite := by
    classical
    refine hSfin.toFinset.powerset.finite_toSet.subset fun σ ⟨_, hσS⟩ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact fun v hv ↦ hSfin.mem_toFinset.mpr (hσS hv)
  have hC : IsCompact (SimplicialMetric.ofRealization ''
      {x : K.Realization | x.val.support ∈ L}) :=
    (K.isCompact_setOf_support_mem hLK hLfin).image (continuous_ofRealization K)
  refine IsCompact.of_isClosed_subset hC Metric.isClosed_closedBall fun x hx ↦ ?_
  rw [Metric.mem_closedBall] at hx
  refine ⟨x.toRealization, ⟨support_mem K x.toRealization, fun v hv ↦ ?_⟩, rfl⟩
  have hv_le : dist x (SimplicialMetric.vertex K v) ≤ 1 :=
    dist_vertex_le_of_mem_support K x hv
  have hdist_u0v : (K.oneSkeleton.dist u₀ v : ℝ) ≤ N := by
    have htri := dist_triangle4 (SimplicialMetric.vertex K u₀) x₀ x
      (SimplicialMetric.vertex K v)
    rw [dist_comm (SimplicialMetric.vertex K u₀) x₀, dist_comm x₀ x, dist_vertex] at htri
    have hN : max r 0 + 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hr : r ≤ max r 0 := le_max_left r 0
    linarith
  exact Nat.cast_le.mp hdist_u0v

/-- When every vertex of `K` has finite closed star and `K.oneSkeleton` is connected,
`K.SimplicialMetric` is a proper metric space (`ProperSpace`). -/
theorem properSpace_simplicialMetric_of_finite_vertex_stars [DecidableEq V]
    [Fact K.oneSkeleton.Connected]
    (hfin : ∀ v : V,
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite) :
    ProperSpace K.SimplicialMetric :=
  let _ : K.oneSkeleton.LocallyFinite := oneSkeletonLocallyFiniteOfFiniteVertexStars K hfin
  properSpace_simplicialMetric_of_locallyFinite K

end TopologyAndProper

/-! ### 5. Subcomplex Maps, Skeleton Quasi-Isometries, and Simplicial Group Actions -/

section MapsAndActions

variable {V : Type*}

private lemma realDist_map_le (K L : AbstractSimplicialComplex V)
    (hconnK : K.oneSkeleton.Connected) (f : K.Realization → L.Realization)
    (hf_same : ∀ {a b : K.Realization}, SameSimplex K a b → SameSimplex L (f a) (f b))
    (hf_l1 : ∀ a b : K.Realization, l1HalfDist L (f a) (f b) = l1HalfDist K a b)
    (x y : K.Realization) :
    realDist L (f x) (f y) ≤ realDist K x y := by
  obtain ⟨c₀⟩ := SimplexChain.exists_of_connected K hconnK x y
  refine le_csInf ⟨c₀.length, c₀, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩; clear c₀
  have map_chain : ∀ {a b : K.Realization} (ch : SimplexChain K a b),
      ∃ ch' : SimplexChain L (f a) (f b), ch'.length = ch.length := fun ch ↦ by
    induction ch with
    | nil a => exact ⟨SimplexChain.nil _, rfl⟩
    | @cons a d e had ch ih =>
      obtain ⟨ch', hlen⟩ := ih
      exact ⟨SimplexChain.cons (hf_same had) ch', by simp [SimplexChain.length, hf_l1 a d, hlen]⟩
  obtain ⟨c', hlen⟩ := map_chain c
  exact (realDist_le_length L c').trans_eq hlen

/-- Dimension-bounded subcomplexes factor through the corresponding skeleton. -/
theorem le_skeleton_of_dimension_le {K L : AbstractSimplicialComplex V} {m : ℕ}
    (hKL : K ≤ L) (hdim : K.dimension ≤ (m : WithBot ℕ∞)) : K ≤ L.skeleton m :=
  fun σ hσ ↦ mem_skeleton.mpr ⟨hKL hσ, by
    have hc : σ.card - 1 ≤ m := by exact_mod_cast (dimension_le_iff.mp hdim) σ hσ
    omega⟩

/-- For `m ≥ 1`, the `m`-skeleton of `K` has connected `1`-skeleton whenever `K.oneSkeleton` is
connected. -/
theorem connected_oneSkeleton_skeleton (K : AbstractSimplicialComplex V) {m : ℕ} (hm : 1 ≤ m)
    (hconn : K.oneSkeleton.Connected) : (K.skeleton m).oneSkeleton.Connected := by
  have hsk : (K.skeleton m).oneSkeleton = K.oneSkeleton :=
    PreAbstractSimplicialComplex.oneSkeleton_skeleton K.toPreAbstractSimplicialComplex hm
  rwa [hsk]

/-- For `m ≥ 1`, `(K.skeleton m).oneSkeleton.WithGraphDist` is Gromov hyperbolic whenever
`K.oneSkeleton.WithGraphDist` is Gromov hyperbolic. -/
theorem isGromovHyperbolic_withGraphDist_skeleton (K : AbstractSimplicialComplex V) {m : ℕ}
    (hm : 1 ≤ m) [Fact K.oneSkeleton.Connected] [Fact (K.skeleton m).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist] :
    Metric.IsGromovHyperbolic (K.skeleton m).oneSkeleton.WithGraphDist := by
  have hsk : (K.skeleton m).oneSkeleton = K.oneSkeleton :=
    PreAbstractSimplicialComplex.oneSkeleton_skeleton K.toPreAbstractSimplicialComplex hm
  exact (Isometry.of_dist_eq (f := fun w : (K.skeleton m).oneSkeleton.WithGraphDist ↦
      (SimpleGraph.WithGraphDist.ofVert (Γ := K.oneSkeleton) w.toVert)) fun a b ↦ by
    simp [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hsk]).isGromovHyperbolic

/-- Continuous $1$-Lipschitz map on `SimplicialMetric` induced by a subcomplex inclusion
`K ≤ L`. -/
noncomputable def simplicialMetricMap {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [hconnK : Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] :
    C(K.SimplicialMetric, L.SimplicialMetric) where
  toFun x := SimplicialMetric.ofRealization (realizationMap hKL x.toRealization)
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    exact (realDist_map_le K L hconnK.out (realizationMap hKL)
      (fun ⟨σ, hσ, ha, hd⟩ ↦ ⟨σ, hKL hσ, by simpa [realizationMap_val] using ha,
        by simpa [realizationMap_val] using hd⟩)
      (fun a b ↦ by simp [l1HalfDist_def, realizationMap_val])
      y.toRealization x.toRealization).trans_lt hy

@[simp]
theorem simplicialMetricMap_apply {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] (x : K.SimplicialMetric) :
    simplicialMetricMap hKL x =
      SimplicialMetric.ofRealization (realizationMap hKL x.toRealization) := rfl

theorem simplicialMetricMap_vertex {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] (v : V) :
    simplicialMetricMap hKL (SimplicialMetric.vertex K v) = SimplicialMetric.vertex L v :=
  SimplicialMetric.ext (Subtype.ext (by simp))

/-- Subcomplex inclusion `simplicialMetricMap` is $1$-Lipschitz. -/
theorem lipschitzWith_simplicialMetricMap {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [hconnK : Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] :
    LipschitzWith 1 (simplicialMetricMap hKL) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  exact realDist_map_le K L hconnK.out (realizationMap hKL)
    (fun ⟨σ, hσ, ha, hd⟩ ↦ ⟨σ, hKL hσ, by simpa [realizationMap_val] using ha,
      by simpa [realizationMap_val] using hd⟩)
    (fun a b ↦ by simp [l1HalfDist_def, realizationMap_val]) x.toRealization y.toRealization

/-- Distance monotonicity under `simplicialMetricMap`. -/
theorem dist_simplicialMetricMap_le {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] (x y : K.SimplicialMetric) :
    dist (simplicialMetricMap hKL x) (simplicialMetricMap hKL y) ≤ dist x y := by
  simpa using (lipschitzWith_simplicialMetricMap hKL).dist_le_mul x y

/-- `simplicialMetricMap` is injective. -/
theorem simplicialMetricMap_injective {K L : AbstractSimplicialComplex V} (hKL : K ≤ L)
    [Fact K.oneSkeleton.Connected] [Fact L.oneSkeleton.Connected] :
    Function.Injective (simplicialMetricMap hKL) := fun _ _ h ↦
  SimplicialMetric.ext (realizationMap_injective hKL (congrArg SimplicialMetric.toRealization h))

/-- For `1 ≤ m`, the inclusion `(K.skeleton m).SimplicialMetric → K.SimplicialMetric` is a
$(1, 4)$-quasi-isometry. -/
theorem isQuasiIsometry_simplicialMetricMap_skeleton_le {K : AbstractSimplicialComplex V}
    {m : ℕ} (hm : 1 ≤ m) [Fact K.oneSkeleton.Connected]
    [Fact (K.skeleton m).oneSkeleton.Connected] :
    Metric.IsQuasiIsometry (1 : ℝ) 4 (simplicialMetricMap (K.skeleton_le m)) := by
  have hsk : (K.skeleton m).oneSkeleton = K.oneSkeleton :=
    PreAbstractSimplicialComplex.oneSkeleton_skeleton K.toPreAbstractSimplicialComplex hm
  refine ⟨⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, fun z ↦ ?_⟩
  · have hhi := dist_simplicialMetricMap_le (K.skeleton_le m) x y
    obtain ⟨u, _, hxu⟩ := exists_vertex_dist_le_one (K.skeleton m) x
    obtain ⟨v, _, hyv⟩ := exists_vertex_dist_le_one (K.skeleton m) y
    have hdx_img : dist (simplicialMetricMap (K.skeleton_le m) x)
        (SimplicialMetric.vertex K u) ≤ 1 := by
      rw [← simplicialMetricMap_vertex (K.skeleton_le m)]
      exact (dist_simplicialMetricMap_le (K.skeleton_le m) x _).trans hxu
    have hdy_img : dist (simplicialMetricMap (K.skeleton_le m) y)
        (SimplicialMetric.vertex K v) ≤ 1 := by
      rw [← simplicialMetricMap_vertex (K.skeleton_le m)]
      exact (dist_simplicialMetricMap_le (K.skeleton_le m) y _).trans hyv
    have hv_eq : dist (SimplicialMetric.vertex (K.skeleton m) u)
        (SimplicialMetric.vertex (K.skeleton m) v) =
        dist (SimplicialMetric.vertex K u) (SimplicialMetric.vertex K v) := by
      rw [dist_vertex, dist_vertex, hsk]
    have htri1 := dist_triangle4 x (SimplicialMetric.vertex (K.skeleton m) u)
      (SimplicialMetric.vertex (K.skeleton m) v) y
    have htri2 := dist_triangle4 (SimplicialMetric.vertex K u)
      (simplicialMetricMap (K.skeleton_le m) x)
      (simplicialMetricMap (K.skeleton_le m) y) (SimplicialMetric.vertex K v)
    rw [dist_comm (SimplicialMetric.vertex K u)
      (simplicialMetricMap (K.skeleton_le m) x)] at htri2
    rw [dist_comm (SimplicialMetric.vertex (K.skeleton m) v) y] at htri1
    rw [inv_one, one_mul]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨w, _, hzw⟩ := exists_vertex_dist_le_one K z
    refine ⟨SimplicialMetric.vertex (K.skeleton m) w, ?_⟩
    rw [simplicialMetricMap_vertex, dist_comm]
    exact hzw.trans (by norm_num)

private lemma l1HalfDist_smul [DecidableEq V] (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] (g : G) (x y : K.Realization) :
    l1HalfDist K ((K.smulSimplicialMap g).realizationMap x)
      ((K.smulSimplicialMap g).realizationMap y) = l1HalfDist K x y := by
  have hval : ∀ z : K.Realization,
      ((K.smulSimplicialMap g).realizationMap z).val = Finsupp.mapDomain (g • ·) z.val := fun z ↦
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (K.smulSimplicialMap g) z
  let s : Finset V := x.val.support ∪ y.val.support
  have hsx : ((K.smulSimplicialMap g).realizationMap x).val.support ⊆ s.image (g • ·) := by
    rw [hval]
    exact Finsupp.mapDomain_support.trans (Finset.image_subset_image Finset.subset_union_left)
  have hsy : ((K.smulSimplicialMap g).realizationMap y).val.support ⊆ s.image (g • ·) := by
    rw [hval]
    exact Finsupp.mapDomain_support.trans (Finset.image_subset_image Finset.subset_union_right)
  rw [l1HalfDist_eq_sum K hsx hsy,
    l1HalfDist_eq_sum K Finset.subset_union_left Finset.subset_union_right,
    Finset.sum_image (fun a _ b _ h ↦ MulAction.injective g h)]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hval x, hval y, Finsupp.mapDomain_apply_of_injective (MulAction.injective g),
    Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]

private lemma sameSimplex_smul [DecidableEq V] (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] (g : G) {x y : K.Realization}
    (h : SameSimplex K x y) :
    SameSimplex K ((K.smulSimplicialMap g).realizationMap x)
      ((K.smulSimplicialMap g).realizationMap y) := by
  obtain ⟨σ, hσ, hx, hy⟩ := h
  refine ⟨σ.image (g • ·), IsSimplicialAction.image_smul_mem g hσ, ?_, ?_⟩
  · rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      show (K.smulSimplicialMap g : V → V) = (g • ·) from rfl]
    exact (Finset.coe_subset.mpr Finsupp.mapDomain_support).trans
      (by simpa [Finset.coe_image] using Set.image_mono hx)
  · rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      show (K.smulSimplicialMap g : V → V) = (g • ·) from rfl]
    exact (Finset.coe_subset.mpr Finsupp.mapDomain_support).trans
      (by simpa [Finset.coe_image] using Set.image_mono hy)

/-- Left `G`-action on `K.SimplicialMetric` induced by `[K.IsSimplicialAction G]`. -/
@[instance_reducible]
noncomputable def simplicialMetricMulAction (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] : MulAction G K.SimplicialMetric :=
  let _ : MulAction G K.Realization := realizationMulAction K G
  { smul := fun g x ↦ SimplicialMetric.ofRealization (g • x.toRealization)
    one_smul := fun x ↦ SimplicialMetric.ext (one_smul G x.toRealization)
    mul_smul := fun g h x ↦ SimplicialMetric.ext (mul_smul g h x.toRealization) }

/-- Every simplicial group action `[K.IsSimplicialAction G]` induces a group homomorphism
`G →* (K.SimplicialMetric ≃ᵢ K.SimplicialMetric)` by isometries of `K.SimplicialMetric`. -/
noncomputable def simplicialActionIso (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] [hconn : Fact K.oneSkeleton.Connected] :
    G →* (K.SimplicialMetric ≃ᵢ K.SimplicialMetric) :=
  let _ : MulAction G K.Realization := realizationMulAction K G
  { toFun := fun g ↦
      { toFun := fun x ↦ SimplicialMetric.ofRealization (g • x.toRealization)
        invFun := fun x ↦ SimplicialMetric.ofRealization (g⁻¹ • x.toRealization)
        left_inv := fun x ↦ SimplicialMetric.ext (inv_smul_smul g x.toRealization)
        right_inv := fun x ↦ SimplicialMetric.ext (smul_inv_smul g x.toRealization)
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          let _ := Classical.decEq V
          have hstep : ∀ (h : G) (a b : K.Realization),
              realDist K (h • a) (h • b) ≤ realDist K a b := fun h a b ↦
            realDist_map_le K K hconn.out (fun z ↦ (K.smulSimplicialMap h).realizationMap z)
              (fun hab ↦ sameSimplex_smul K G h hab) (fun a b ↦ l1HalfDist_smul K G h a b) a b
          refine le_antisymm (hstep g x.toRealization y.toRealization) ?_
          have h := hstep g⁻¹ (g • x.toRealization) (g • y.toRealization)
          rwa [inv_smul_smul, inv_smul_smul] at h }
    map_one' := IsometryEquiv.ext fun x ↦ SimplicialMetric.ext (one_smul G x.toRealization)
    map_mul' := fun g h ↦
      IsometryEquiv.ext fun x ↦ SimplicialMetric.ext (mul_smul g h x.toRealization) }

@[simp]
theorem simplicialActionIso_apply (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] [Fact K.oneSkeleton.Connected]
    (g : G) (x : K.SimplicialMetric) :
    K.simplicialActionIso G g x =
      SimplicialMetric.ofRealization (@SMul.smul _ _ (realizationMulAction K G).toSMul g
        x.toRealization) := rfl

theorem simplicialActionIso_vertex (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] [Fact K.oneSkeleton.Connected]
    (g : G) (v : V) :
    K.simplicialActionIso G g (SimplicialMetric.vertex K v) =
      SimplicialMetric.vertex K (g • v) := by
  classical
  apply SimplicialMetric.ext; apply Subtype.ext
  change ((K.smulSimplicialMap g).realizationMap (K.vertex v)).val = (K.vertex (g • v)).val
  simp [vertex_val]

/-- A simplicial action with finitely many vertex orbits acts cocompactly by isometries on
`K.SimplicialMetric`. -/
theorem exists_dist_simplicialActionIso_le_of_finite_orbitRel
    (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
    [K.IsSimplicialAction G] [Fact K.oneSkeleton.Connected]
    [Finite (MulAction.orbitRel.Quotient G V)] (o : K.SimplicialMetric) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ y : K.SimplicialMetric,
      ∃ g : G, dist (K.simplicialActionIso G g o) y ≤ r₀ := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  obtain ⟨v₀, _⟩ := (K.isRelLowerSet_faces (support_mem K o.toRealization)).1
  have hne : (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)).Nonempty :=
    ⟨Quotient.mk _ v₀, Finset.mem_univ _⟩
  let D : ℝ := (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)).sup' hne
    fun q ↦ dist o (SimplicialMetric.vertex K q.out)
  have hD_nonneg : 0 ≤ D :=
    dist_nonneg.trans (Finset.le_sup' (fun q : MulAction.orbitRel.Quotient G V ↦
      dist o (SimplicialMetric.vertex K q.out)) (Finset.mem_univ (Quotient.mk _ v₀)))
  refine ⟨D + 1, by linarith, fun y ↦ ?_⟩
  obtain ⟨v, _, hyv⟩ := exists_vertex_dist_le_one K y
  let q : MulAction.orbitRel.Quotient G V := Quotient.mk (MulAction.orbitRel G V) v
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
  have hg' : g⁻¹ • q.out = v := inv_smul_eq_iff.mpr hg.symm
  refine ⟨g⁻¹, ?_⟩
  have h1 : dist (K.simplicialActionIso G g⁻¹ o) (SimplicialMetric.vertex K v) =
      dist o (SimplicialMetric.vertex K q.out) := by
    rw [← hg', ← simplicialActionIso_vertex K G g⁻¹ q.out]
    exact (K.simplicialActionIso G g⁻¹).dist_eq o (SimplicialMetric.vertex K q.out)
  have hD_le : dist o (SimplicialMetric.vertex K q.out) ≤ D :=
    Finset.le_sup' (fun q' : MulAction.orbitRel.Quotient G V ↦
      dist o (SimplicialMetric.vertex K q'.out)) (Finset.mem_univ q)
  have htri := dist_triangle (K.simplicialActionIso G g⁻¹ o) (SimplicialMetric.vertex K v) y
  rw [dist_comm (SimplicialMetric.vertex K v) y] at htri
  linarith

/-- Finiteness of the simplicial quotient `K.quotient G` implies finiteness of the vertex-orbit
quotient `V / G`. -/
theorem finite_orbitRel_quotient_of_finite_quotient (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] (hfin : (K.quotient G).faces.Finite) :
    Finite (MulAction.orbitRel.Quotient G V) :=
  have : Finite (K.quotient G).faces := hfin
  Finite.of_injective (fun q : MulAction.orbitRel.Quotient G V ↦
    (⟨{q}, (K.quotient G).singleton_mem q⟩ : (K.quotient G).faces))
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)

/-- Cocompactness from a finite simplicial quotient: if `(K.quotient G).faces.Finite`, then
`G` acts cocompactly by isometries on `K.SimplicialMetric`. -/
theorem exists_dist_simplicialActionIso_le_of_finite_quotient (K : AbstractSimplicialComplex V)
    (G : Type*) [Group G] [MulAction G V] [K.IsSimplicialAction G]
    [Fact K.oneSkeleton.Connected] (hfin : (K.quotient G).faces.Finite)
    (o : K.SimplicialMetric) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ y : K.SimplicialMetric,
      ∃ g : G, dist (K.simplicialActionIso G g o) y ≤ r₀ :=
  have _ : Finite (MulAction.orbitRel.Quotient G V) :=
    finite_orbitRel_quotient_of_finite_quotient K G hfin
  exists_dist_simplicialActionIso_le_of_finite_orbitRel K G o

end MapsAndActions

/-! ### 6. `[Nontrivial]` Witnesses on `Fin 2` and the Integer Line Complex -/

section Witnesses

/-- The `1`-skeleton of `⊤ : AbstractSimplicialComplex (Fin 2)` is connected. -/
theorem connected_oneSkeleton_top_fin_two :
    (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Connected := by
  rw [oneSkeleton_top]; exact SimpleGraph.connected_top

/-- Positive `[Nontrivial]` finite witness: distance between vertices `0` and `1` in
`(⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric` equals `1`. -/
theorem dist_vertex_top_fin_two :
    have _ : Fact (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Connected :=
      ⟨connected_oneSkeleton_top_fin_two⟩
    dist (SimplicialMetric.vertex (⊤ : AbstractSimplicialComplex (Fin 2)) 0)
      (SimplicialMetric.vertex (⊤ : AbstractSimplicialComplex (Fin 2)) 1) = 1 := by
  have _ : Fact (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Connected :=
    ⟨connected_oneSkeleton_top_fin_two⟩
  dsimp only; rw [dist_vertex]
  have hadj : (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Adj 0 1 := by
    rw [oneSkeleton_top, SimpleGraph.top_adj]; decide
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; norm_num

/-- Positive `[Nontrivial]` finite witness:
`(⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric` is nontrivial, proper, roughly
geodesic, and Gromov hyperbolic. -/
theorem nontrivial_proper_hyperbolic_top_fin_two :
    let _ : Fact (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Connected :=
      ⟨connected_oneSkeleton_top_fin_two⟩
    Nontrivial (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric ∧
      ProperSpace (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric ∧
      Metric.IsRoughlyGeodesic (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric ∧
      Metric.IsGromovHyperbolic (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric := by
  have _ : Fact (⊤ : AbstractSimplicialComplex (Fin 2)).oneSkeleton.Connected :=
    ⟨connected_oneSkeleton_top_fin_two⟩
  have _ : ProperSpace (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric :=
    properSpace_simplicialMetric_of_finite_vertex_stars _ fun _ ↦ Set.toFinite _
  have _ : BoundedSpace (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric := by
    refine ⟨Metric.isBounded_iff.mpr ⟨2, fun x _ y _ ↦ ?_⟩⟩
    have htri := dist_triangle x (SimplicialMetric.vertex _ 0) y
    have h0 : dist x (SimplicialMetric.vertex _ 0) ≤ 1 :=
      (dist_le_l1HalfDist_of_sameSimplex _ ⟨Finset.univ,
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
        by rw [Finset.coe_univ]; exact Set.subset_univ _,
        by rw [Finset.coe_univ]; exact Set.subset_univ _⟩).trans (l1HalfDist_vertex_le_one _ _ _)
    have h1 : dist y (SimplicialMetric.vertex _ 0) ≤ 1 :=
      (dist_le_l1HalfDist_of_sameSimplex _ ⟨Finset.univ,
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
        by rw [Finset.coe_univ]; exact Set.subset_univ _,
        by rw [Finset.coe_univ]; exact Set.subset_univ _⟩).trans (l1HalfDist_vertex_le_one _ _ _)
    rw [dist_comm (SimplicialMetric.vertex _ 0) y] at htri; linarith
  have _ : Metric.IsGromovHyperbolic (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric :=
    Metric.isGromovHyperbolic_of_boundedSpace
      (X := (⊤ : AbstractSimplicialComplex (Fin 2)).SimplicialMetric)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Integer line simple graph on `ℤ` with `Adj a b ↔ |a - b| = 1`. -/
def intLineGraph : SimpleGraph ℤ where
  Adj a b := |a - b| = 1
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Adjacency characterization for `intLineGraph`. -/
@[simp, grind =]
theorem intLineGraph_adj {a b : ℤ} : intLineGraph.Adj a b ↔ |a - b| = 1 := Iff.rfl

/-- `intLineGraph` is connected. -/
theorem connected_intLineGraph : intLineGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ z : ℤ, intLineGraph.Reachable 0 z from (h0 u).symm.trans (h0 v)
  intro z; rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by
        rw [intLineGraph_adj]; push_cast; rw [show (k : ℤ) - (k + 1) = -1 by ring]; norm_num))
  · induction n with
    | zero => simp
    | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by
        rw [intLineGraph_adj]; push_cast; rw [show -(k : ℤ) - -(k + 1) = 1 by ring]; norm_num))

/-- `intLineGraph` is locally finite. -/
noncomputable instance instLocallyFiniteIntLineGraph : intLineGraph.LocallyFinite := fun a ↦ by
  have hsub : {b : ℤ | intLineGraph.Adj a b} ⊆ ({a - 1, a + 1} : Finset ℤ) := fun b hb ↦ by
    rw [Set.mem_ofPred_eq, intLineGraph_adj] at hb
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hb with h | h <;> omega
  exact (Finset.finite_toSet {a - 1, a + 1}).subset hsub |>.fintype

private lemma intLineGraph_dist_eq (u v : ℤ) : intLineGraph.dist u v = (u - v).natAbs := by
  have hle : (u - v).natAbs ≤ intLineGraph.dist u v := by
    obtain ⟨p, hp⟩ := connected_intLineGraph.exists_walk_length_eq_dist u v
    rw [← hp]; clear hp
    induction p with
    | nil => simp
    | @cons a b c hadj p ih =>
      rw [intLineGraph_adj] at hadj; rw [SimpleGraph.Walk.length_cons]
      have hab : (a - b).natAbs = 1 := by
        rcases abs_eq (zero_le_one (α := ℤ)) |>.mp hadj with h | h <;> omega
      omega
  have hge : intLineGraph.dist u v ≤ (u - v).natAbs := by
    suffices h : ∀ (d : ℕ) (a b : ℤ), (a - b).natAbs = d → intLineGraph.dist a b ≤ d from
      h _ u v rfl
    intro d; induction d with
    | zero => intro a b hab; obtain rfl : a = b := by omega
              simp [SimpleGraph.dist_self]
    | succ k ih =>
      intro a b hab
      let a' : ℤ := if a < b then a + 1 else a - 1
      have hadj : intLineGraph.Adj a a' := by
        rw [intLineGraph_adj]; dsimp only [a']; split_ifs <;> norm_num
      have htri := connected_intLineGraph.dist_triangle (u := a) (v := a') (w := b)
      have h1 : intLineGraph.dist a a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := ih a' b (by dsimp [a']; split_ifs <;> omega)
      omega
  omega

/-- `intLineGraph.WithGraphDist` is isometric to `ℤ`, hence Gromov hyperbolic. -/
theorem isGromovHyperbolic_intLineGraph :
    let _ : Fact intLineGraph.Connected := ⟨connected_intLineGraph⟩
    Metric.IsGromovHyperbolic intLineGraph.WithGraphDist := by
  have _ : Fact intLineGraph.Connected := ⟨connected_intLineGraph⟩
  exact (Isometry.of_dist_eq (f := SimpleGraph.WithGraphDist.toVert (Γ := intLineGraph))
    fun a b ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, intLineGraph_dist_eq,
        Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs]; rfl).isGromovHyperbolic

/-- Infinite `[Nontrivial]` witness: `intLineGraph.cliqueComplex.SimplicialMetric` is
unbounded, proper, roughly geodesic, Gromov hyperbolic, and admits a cocompact simplicial
`Multiplicative ℤ` action. -/
theorem witness_intLineGraph_cliqueComplex :
    let K := intLineGraph.cliqueComplex
    let _ : Fact K.oneSkeleton.Connected :=
      ⟨by rw [SimpleGraph.oneSkeleton_cliqueComplex]; exact connected_intLineGraph⟩
    let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
    Nontrivial K.SimplicialMetric ∧ ProperSpace K.SimplicialMetric ∧
      Metric.IsRoughlyGeodesic K.SimplicialMetric ∧
      Metric.IsGromovHyperbolic K.SimplicialMetric ∧
      K.IsSimplicialAction (Multiplicative ℤ) ∧
      (K.quotient (Multiplicative ℤ)).faces.Finite := by
  let K := intLineGraph.cliqueComplex
  have hsk : K.oneSkeleton = intLineGraph := SimpleGraph.oneSkeleton_cliqueComplex intLineGraph
  have _ : Fact K.oneSkeleton.Connected := ⟨by rw [hsk]; exact connected_intLineGraph⟩
  have _ : Fact intLineGraph.Connected := ⟨connected_intLineGraph⟩
  have _ : K.oneSkeleton.LocallyFinite := by rw [hsk]; exact instLocallyFiniteIntLineGraph
  have _ : ProperSpace K.SimplicialMetric := properSpace_simplicialMetric_of_locallyFinite K
  have _ : Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist := by
    have hdist_eq : ∀ u v : ℤ, K.oneSkeleton.dist u v = intLineGraph.dist u v :=
      fun u v ↦ by rw [hsk]
    have _ := isGromovHyperbolic_intLineGraph
    exact (Isometry.of_dist_eq (f := fun w : K.oneSkeleton.WithGraphDist ↦
        (SimpleGraph.WithGraphDist.ofVert (Γ := intLineGraph) w.toVert)) fun a b ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.dist_withGraphDist,
        SimpleGraph.realDist_def, SimpleGraph.realDist_def, hdist_eq]).isGromovHyperbolic
  let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
  have hact : K.IsSimplicialAction (Multiplicative ℤ) := ⟨fun g σ hσ ↦ by
    rw [SimpleGraph.mem_cliqueComplex_iff] at hσ ⊢
    refine ⟨Finset.Nonempty.map hσ.1, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have hadj := hσ.2 ha' hb' (fun h ↦ hab (by subst h; rfl))
    change intLineGraph.Adj (Multiplicative.toAdd g + a') (Multiplicative.toAdd g + b')
    rw [intLineGraph_adj] at hadj ⊢; simpa [add_sub_add_left_eq_sub] using hadj⟩
  have hquot : (K.quotient (Multiplicative ℤ)).faces.Finite := by
    have huniq : ∀ q : MulAction.orbitRel.Quotient (Multiplicative ℤ) ℤ,
        q = Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℤ) 0 := fun q ↦ by
      induction q using Quotient.inductionOn with | h v =>
      exact Quotient.sound ⟨Multiplicative.ofAdd v, by
        change Multiplicative.toAdd (Multiplicative.ofAdd v) + 0 = v; simp⟩
    have : Subsingleton (MulAction.orbitRel.Quotient (Multiplicative ℤ) ℤ) :=
      ⟨fun q₁ q₂ ↦ (huniq q₁).trans (huniq q₂).symm⟩
    have : Finite (Finset (MulAction.orbitRel.Quotient (Multiplicative ℤ) ℤ)) := inferInstance
    exact Set.toFinite _
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hact, hquot⟩

end Witnesses

end AbstractSimplicialComplex
