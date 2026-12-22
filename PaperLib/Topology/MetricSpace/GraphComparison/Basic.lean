module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graph Comparison in Metric Spaces: Models, Hilbert Equivalence, and Connected Components

This module develops the foundational theory of graph comparison on pseudometric spaces, following
Lebedeva--Petrunin--Zolotov and Lebedeva--Petrunin:

1. **Comparison models and graph comparison (`SimpleGraph.IsComparisonModel`,
   `SimpleGraph.MeetsComparison`)**: given a simple graph $G = (V, E)$ and vertex configurations
   $x : V \to X$ and $y : V \to Y$ in pseudometric spaces, $y$ is a $G$-comparison model of $x$ if
   adjacent pairs do not expand ($\mathrm{dist}(y(u), y(v)) \le \mathrm{dist}(x(u), x(v))$ for
   $u \sim_G v$) and nonadjacent pairs do not contract
   ($\mathrm{dist}(x(u), x(v)) \le \mathrm{dist}(y(u), y(v))$ for $u \not\sim_G v$). A pseudometric
   space $X$ meets $G$-comparison if every configuration $x : V \to X$ admits a comparison model in
   $\ell^2(\mathbb{N}, \mathbb{R})$.
2. **Hilbert, Euclidean, and real-line model equivalences
   (`SimpleGraph.meetsComparison_of_real_models`,
   `SimpleGraph.meetsComparison_of_innerProductSpace_models`,
   `SimpleGraph.meetsComparison_iff_exists_hilbert`,
   `SimpleGraph.meetsComparison_iff_euclideanSpace`)**: for finite vertex sets, existence of models
   in $\ell^2(\mathbb{N}, \mathbb{R})$ is equivalent to existence of models in arbitrary real
   Hilbert spaces (in any universe), in finite-dimensional Euclidean space $\mathbb{R}^V$, and is
   implied by existence of models in any real inner-product space or in $\mathbb{R}$.
3. **Permanence and triviality properties (`SimpleGraph.MeetsComparison.of_iso`,
   `SimpleGraph.MeetsComparison.of_isometry`, `SimpleGraph.meetsComparison_of_innerProductSpace`,
   `SimpleGraph.meetsComparison_top`, `SimpleGraph.MeetsComparison.induce`)**: invariance under
   graph isomorphisms and metric isometries, automatic satisfaction by real inner-product spaces,
   complete graphs, and subsingleton vertex or target spaces, and hereditary passage to induced
   subgraphs.
4. **Connected-component decomposition
   (`SimpleGraph.meetsComparison_iff_forall_connectedComponent`)**: for a finite graph $G$, a
   pseudometric space $X$ meets $G$-comparison if and only if $X$ meets the graph comparison of
   every connected component of $G$.

## Main declarations

* `SimpleGraph.IsComparisonModel`, `SimpleGraph.isComparisonModel_iff_ne`,
  `SimpleGraph.IsComparisonModel.comp_isometry`, `SimpleGraph.IsComparisonModel.pullback_isometry`,
  `SimpleGraph.IsComparisonModel.of_iso`, `SimpleGraph.IsComparisonModel.induce`.
* `SimpleGraph.MeetsComparison`, `SimpleGraph.meetsComparison_of_real_models`,
  `SimpleGraph.meetsComparison_of_innerProductSpace_models`,
  `SimpleGraph.meetsComparison_iff_exists_hilbert`,
  `SimpleGraph.meetsComparison_iff_euclideanSpace`.
* `SimpleGraph.MeetsComparison.of_iso`, `SimpleGraph.Iso.meetsComparison_iff`,
  `SimpleGraph.MeetsComparison.of_isometry`, `IsometryEquiv.meetsComparison_iff`,
  `SimpleGraph.meetsComparison_of_innerProductSpace`, `SimpleGraph.meetsComparison_top`,
  `SimpleGraph.meetsComparison_of_subsingleton_verts`,
  `SimpleGraph.meetsComparison_of_subsingleton`, `SimpleGraph.MeetsComparison.induce`.
* `SimpleGraph.meetsComparison_iff_forall_connectedComponent`.

## References

* Nina Lebedeva, Anton Petrunin, *Graph comparison meets Alexandrov*, arXiv:2212.08016 (2022)
  (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal

namespace SimpleGraph

/-! ### Comparison Models and Graph Comparison -/

/-- Given vertex configurations $x : V \to X$ and $y : V \to Y$ of a simple graph $G$ in
pseudometric spaces $X$ and $Y$, `G.IsComparisonModel x y` states that adjacent vertices do not
expand ($\mathrm{dist}(y(u), y(v)) \le \mathrm{dist}(x(u), x(v))$ whenever $u \sim_G v$) and
nonadjacent vertices do not contract ($\mathrm{dist}(x(u), x(v)) \le \mathrm{dist}(y(u), y(v))$
whenever $u \not\sim_G v$). -/
def IsComparisonModel {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : SimpleGraph V) (x : V → X) (y : V → Y) : Prop :=
  (∀ u v, G.Adj u v → dist (y u) (y v) ≤ dist (x u) (x v)) ∧
    (∀ u v, ¬ G.Adj u v → dist (x u) (x v) ≤ dist (y u) (y v))

/-- Definitional unfolding of `SimpleGraph.IsComparisonModel`. -/
theorem isComparisonModel_def {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : SimpleGraph V) (x : V → X) (y : V → Y) :
    G.IsComparisonModel x y =
      ((∀ u v, G.Adj u v → dist (y u) (y v) ≤ dist (x u) (x v)) ∧
        (∀ u v, ¬ G.Adj u v → dist (x u) (x v) ≤ dist (y u) (y v))) := by rfl

/-- Characterization of `SimpleGraph.IsComparisonModel` via edge non-expansion and non-edge
non-contraction. -/
@[simp, grind =]
theorem isComparisonModel_iff {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {x : V → X} {y : V → Y} :
    G.IsComparisonModel x y ↔
      (∀ u v, G.Adj u v → dist (y u) (y v) ≤ dist (x u) (x v)) ∧
        (∀ u v, ¬ G.Adj u v → dist (x u) (x v) ≤ dist (y u) (y v)) := by rfl

/-- Diagonal pairs satisfy non-contraction automatically, so `SimpleGraph.IsComparisonModel` only
requires the non-edge inequality on distinct vertices $u \neq v$. -/
theorem isComparisonModel_iff_ne {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {x : V → X} {y : V → Y} :
    G.IsComparisonModel x y ↔
      (∀ u v, G.Adj u v → dist (y u) (y v) ≤ dist (x u) (x v)) ∧
        (∀ u v, u ≠ v → ¬ G.Adj u v → dist (x u) (x v) ≤ dist (y u) (y v)) := by
  refine ⟨fun h ↦ ⟨h.1, fun u v _ hnadj ↦ h.2 u v hnadj⟩, fun h ↦ ⟨h.1, fun u v hnadj ↦ ?_⟩⟩
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact h.2 u v hne hnadj

/-- In a comparison model, the model distance between adjacent vertices is at most the original
distance. -/
theorem IsComparisonModel.dist_le_of_adj {V X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {G : SimpleGraph V} {x : V → X} {y : V → Y}
    (h : G.IsComparisonModel x y) {u v : V} (hadj : G.Adj u v) :
    dist (y u) (y v) ≤ dist (x u) (x v) :=
  h.1 u v hadj

/-- In a comparison model, the original distance between nonadjacent vertices is at most the
model distance. -/
theorem IsComparisonModel.dist_le_of_not_adj {V X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {G : SimpleGraph V} {x : V → X} {y : V → Y}
    (h : G.IsComparisonModel x y) {u v : V} (hnadj : ¬ G.Adj u v) :
    dist (x u) (x v) ≤ dist (y u) (y v) :=
  h.2 u v hnadj

/-- Post-composing the target configuration with an isometry preserves comparison models. -/
theorem IsComparisonModel.comp_isometry {V X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {G : SimpleGraph V} {x : V → X} {y : V → Y}
    {f : Y → Z} (hf : Isometry f) (h : G.IsComparisonModel x y) :
    G.IsComparisonModel x (f ∘ y) :=
  ⟨fun u v hadj ↦ by simpa only [Function.comp_apply, hf.dist_eq] using h.1 u v hadj,
    fun u v hnadj ↦ by simpa only [Function.comp_apply, hf.dist_eq] using h.2 u v hnadj⟩

/-- Pulling back the source configuration along an isometry preserves comparison models. -/
theorem IsComparisonModel.pullback_isometry {V X X' Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace X'] [PseudoMetricSpace Y] {G : SimpleGraph V} {x : V → X} {y : V → Y}
    {f : X → X'} (hf : Isometry f) (h : G.IsComparisonModel (f ∘ x) y) :
    G.IsComparisonModel x y :=
  ⟨fun u v hadj ↦ by simpa only [Function.comp_apply, hf.dist_eq] using h.1 u v hadj,
    fun u v hnadj ↦ by simpa only [Function.comp_apply, hf.dist_eq] using h.2 u v hnadj⟩

/-- Pulling back both configurations along a graph isomorphism $e : G' \simeq_g G$ preserves
comparison models. -/
theorem IsComparisonModel.of_iso {V V' X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {G' : SimpleGraph V'} {x : V → X} {y : V → Y}
    (e : G' ≃g G) (h : G.IsComparisonModel x y) :
    G'.IsComparisonModel (x ∘ e) (y ∘ e) :=
  ⟨fun u v hadj ↦ h.1 (e u) (e v) (e.map_adj_iff.mpr hadj),
    fun u v hnadj ↦ h.2 (e u) (e v) (mt e.map_adj_iff.mp hnadj)⟩

/-- Restricting configurations to a vertex subset $s \subseteq V$ yields a comparison model for
the induced subgraph `G.induce s`. -/
theorem IsComparisonModel.induce {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {x : V → X} {y : V → Y} (h : G.IsComparisonModel x y) (s : Set V) :
    (G.induce s).IsComparisonModel (x ∘ Subtype.val) (y ∘ Subtype.val) :=
  ⟨fun u v hadj ↦ h.1 u.val v.val hadj, fun u v hnadj ↦ h.2 u.val v.val hnadj⟩

/-- A pseudometric space $X$ meets the **$G$-comparison** if every vertex configuration
$x : V \to X$ admits a comparison model $y : V \to \ell^2(\mathbb{N}, \mathbb{R})$ in the real
separable Hilbert space $\ell^2$. -/
def MeetsComparison {V : Type*} (G : SimpleGraph V) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x : V → X, ∃ y : V → lp (fun _ : ℕ ↦ ℝ) 2, G.IsComparisonModel x y

/-- Definitional unfolding of `SimpleGraph.MeetsComparison`. -/
theorem meetsComparison_def {V : Type*} (G : SimpleGraph V) (X : Type*) [PseudoMetricSpace X] :
    G.MeetsComparison X =
      ∀ x : V → X, ∃ y : V → lp (fun _ : ℕ ↦ ℝ) 2, G.IsComparisonModel x y := by rfl

/-- Characterization of `SimpleGraph.MeetsComparison` via existence of $\ell^2$ comparison
models. -/
@[simp, grind =]
theorem meetsComparison_iff {V : Type*} {G : SimpleGraph V} {X : Type*} [PseudoMetricSpace X] :
    G.MeetsComparison X ↔
      ∀ x : V → X, ∃ y : V → lp (fun _ : ℕ ↦ ℝ) 2, G.IsComparisonModel x y := by rfl

/-! ### Hilbert, Euclidean, and Real-Line Model Equivalences -/

/-- If every vertex configuration $x : V \to X$ admits a comparison model on the real line
$\mathbb{R}$, then $X$ meets $G$-comparison. -/
theorem meetsComparison_of_real_models {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (h : ∀ x : V → X, ∃ y : V → ℝ, G.IsComparisonModel x y) : G.MeetsComparison X := by
  intro x
  rcases h x with ⟨y, hy⟩
  have h12 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨lp.single 2 (0 : ℕ) ∘ y,
    hy.comp_isometry (lp.isometry_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (0 : ℕ))⟩

private noncomputable def euclideanFinToLp (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ n ∈ Finset.range d, lp.single 2 n (if h : n < d then z.ofLp ⟨n, h⟩ else 0)

private lemma isometry_euclideanFinToLp (d : ℕ) : Isometry (euclideanFinToLp d) := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), ‖euclideanFinToLp d z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    have hsum := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) hp
      (fun n ↦ if h : n < d then z.ofLp ⟨n, h⟩ else 0) (Finset.range d)
    have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    rw [htoReal, Real.rpow_natCast] at hsum
    simp_rw [Real.rpow_natCast] at hsum
    change ‖euclideanFinToLp d z‖ ^ 2 = ‖z‖ ^ 2
    rw [euclideanFinToLp, hsum, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range
      (fun n ↦ ‖if h : n < d then z.ofLp ⟨n, h⟩ else 0‖ ^ 2) d]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  have hsub : euclideanFinToLp d z₁ - euclideanFinToLp d z₂ = euclideanFinToLp d (z₁ - z₂) := by
    simp only [euclideanFinToLp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← lp.single_sub]
    congr 1
    split_ifs with hn
    · rfl
    · simp
  rw [dist_eq_norm, dist_eq_norm, hsub, hnorm]

private lemma exists_euclideanFin_model_of_innerProductSpace {V H : Type*} [Finite V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : V → H) :
    ∃ (d : ℕ) (_ : d ≤ Nat.card V) (z : V → EuclideanSpace ℝ (Fin d)),
      ∀ u v : V, dist (z u) (z v) = dist (y u) (y v) := by
  classical
  cases nonempty_fintype V
  let s : Finset H := Finset.univ.image y
  have hs_range : (s : Set H) = Set.range y := by ext; simp [s]
  let W : Submodule ℝ H := Submodule.span ℝ (s : Set H)
  have hfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let yW : V → W := fun u ↦ ⟨y u, Submodule.subset_span (hs_range ▸ Set.mem_range_self u)⟩
  let b := (stdOrthonormalBasis ℝ W).repr
  have hd : Module.finrank ℝ W ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact (finrank_span_finset_le_card s).trans Finset.card_image_le
  refine ⟨Module.finrank ℝ W, hd, fun u ↦ b (yW u), fun u v ↦ ?_⟩
  exact b.isometry.dist_eq (yW u) (yW v)

private lemma exists_dist_eq_lp_of_innerProductSpace {V H : Type*} [Finite V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : V → H) :
    ∃ y' : V → lp (fun _ : ℕ ↦ ℝ) 2, ∀ u v : V, dist (y' u) (y' v) = dist (y u) (y v) := by
  obtain ⟨d, _, z, hz⟩ := exists_euclideanFin_model_of_innerProductSpace y
  exact ⟨euclideanFinToLp d ∘ z, fun u v ↦
    ((isometry_euclideanFinToLp d).dist_eq (z u) (z v)).trans (hz u v)⟩

/-- For a finite graph $G$, if every vertex configuration $x : V \to X$ admits a comparison model
in some fixed real inner-product space $H$, then $X$ meets $G$-comparison. -/
theorem meetsComparison_of_innerProductSpace_models {V X H : Type*} [Finite V]
    [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : SimpleGraph V}
    (h : ∀ x : V → X, ∃ y : V → H, G.IsComparisonModel x y) : G.MeetsComparison X := by
  intro x
  rcases h x with ⟨y, hy⟩
  rcases exists_dist_eq_lp_of_innerProductSpace y with ⟨y', hy'⟩
  exact ⟨y', ⟨fun u v hadj ↦ (hy' u v).le.trans (hy.1 u v hadj),
    fun u v hnadj ↦ (hy.2 u v hnadj).trans (hy' u v).symm.le⟩⟩

universe w in
private noncomputable def euclideanFinToULift (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (ULift.{w} (Fin d)) :=
  WithLp.toLp 2 fun i ↦ z.ofLp i.down

universe w in
private lemma isometry_euclideanFinToULift (d : ℕ) :
    Isometry (euclideanFinToULift.{w} d) := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), ‖euclideanFinToULift.{w} d z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.ulift.sum_comp fun i : Fin d ↦ ‖z.ofLp i‖ ^ 2
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  have hsub :
      euclideanFinToULift.{w} d z₁ - euclideanFinToULift.{w} d z₂ =
        euclideanFinToULift.{w} d (z₁ - z₂) := rfl
  rw [dist_eq_norm, dist_eq_norm, hsub, hnorm]

universe w in
/-- For a finite graph $G$, $X$ meets $G$-comparison if and only if every vertex configuration
$x : V \to X$ admits a comparison model in some real Hilbert space in universe `w`. -/
theorem meetsComparison_iff_exists_hilbert {V X : Type*} [Finite V] [PseudoMetricSpace X]
    {G : SimpleGraph V} :
    G.MeetsComparison X ↔
      ∀ x : V → X, ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (y : V → H), G.IsComparisonModel x y := by
  refine ⟨fun hG x ↦ ?_, fun h x ↦ ?_⟩
  · rcases hG x with ⟨y, hy⟩
    rcases exists_euclideanFin_model_of_innerProductSpace y with ⟨d, _, z, hz⟩
    have hz_model : G.IsComparisonModel x z :=
      ⟨fun u v hadj ↦ (hz u v).le.trans (hy.1 u v hadj),
        fun u v hnadj ↦ (hy.2 u v hnadj).trans (hz u v).symm.le⟩
    exact ⟨EuclideanSpace ℝ (ULift.{w} (Fin d)), inferInstance, inferInstance, inferInstance,
      euclideanFinToULift.{w} d ∘ z, hz_model.comp_isometry (isometry_euclideanFinToULift.{w} d)⟩
  · rcases h x with ⟨H, _, _, _, y, hy⟩
    rcases exists_dist_eq_lp_of_innerProductSpace y with ⟨y', hy'⟩
    exact ⟨y', ⟨fun u v hadj ↦ (hy' u v).le.trans (hy.1 u v hadj),
      fun u v hnadj ↦ (hy.2 u v hnadj).trans (hy' u v).symm.le⟩⟩

private noncomputable def euclideanFinEmbed {V : Type*} {d : ℕ} (emb : Fin d ↪ V)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (Function.extend emb z.ofLp 0)

private lemma isometry_euclideanFinEmbed {V : Type*} [Fintype V] {d : ℕ} (emb : Fin d ↪ V) :
    Isometry (euclideanFinEmbed emb) := by
  classical
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), ‖euclideanFinEmbed emb z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsub : (∑ v ∈ Finset.univ.map emb, ‖(euclideanFinEmbed emb z).ofLp v‖ ^ 2) =
        ∑ v : V, ‖(euclideanFinEmbed emb z).ofLp v‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
        have hnot : ¬ ∃ i : Fin d, emb i = v := by simpa [Finset.mem_map] using hv
        simp [euclideanFinEmbed, Function.extend_apply' _ _ _ hnot]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [euclideanFinEmbed, emb.injective.extend_apply]
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  have hsub : euclideanFinEmbed emb z₁ - euclideanFinEmbed emb z₂ =
      euclideanFinEmbed emb (z₁ - z₂) := by
    ext v
    by_cases hv : ∃ i : Fin d, emb i = v
    · rcases hv with ⟨i, rfl⟩
      simp [euclideanFinEmbed, emb.injective.extend_apply]
    · simp [euclideanFinEmbed, Function.extend_apply' _ _ _ hv]
  rw [dist_eq_norm, dist_eq_norm, hsub, hnorm]

/-- For a graph $G$ on a `Fintype` vertex set $V$, $X$ meets $G$-comparison if and only if every
vertex configuration $x : V \to X$ admits a comparison model in $\mathbb{R}^V$ equipped with the
Euclidean $\ell^2$ metric. -/
theorem meetsComparison_iff_euclideanSpace {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    {G : SimpleGraph V} :
    G.MeetsComparison X ↔ ∀ x : V → X, ∃ y : V → EuclideanSpace ℝ V, G.IsComparisonModel x y := by
  refine ⟨fun hG x ↦ ?_, meetsComparison_of_innerProductSpace_models⟩
  rcases hG x with ⟨y, hy⟩
  rcases exists_euclideanFin_model_of_innerProductSpace y with ⟨d, hd, z, hz⟩
  rw [Nat.card_eq_fintype_card] at hd
  let emb : Fin d ↪ V := (Fin.castLEEmb hd).trans (Fintype.equivFin V).symm.toEmbedding
  have hz_model : G.IsComparisonModel x z :=
    ⟨fun u v hadj ↦ (hz u v).le.trans (hy.1 u v hadj),
      fun u v hnadj ↦ (hy.2 u v hnadj).trans (hz u v).symm.le⟩
  exact ⟨euclideanFinEmbed emb ∘ z, hz_model.comp_isometry (isometry_euclideanFinEmbed emb)⟩

/-! ### Permanence and Triviality -/

/-- Pullback of graph comparison along a graph isomorphism $e : G \simeq_g G'$. -/
theorem MeetsComparison.of_iso {V V' X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') (hG' : G'.MeetsComparison X) :
    G.MeetsComparison X := by
  intro x
  rcases hG' (x ∘ e.symm) with ⟨y, hy⟩
  refine ⟨y ∘ e, ?_⟩
  simpa only [Function.comp_def, RelIso.symm_apply_apply] using hy.of_iso e

/-- Graph comparison is invariant under graph isomorphism. -/
theorem Iso.meetsComparison_iff {V V' X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    G.MeetsComparison X ↔ G'.MeetsComparison X :=
  ⟨MeetsComparison.of_iso e.symm, MeetsComparison.of_iso e⟩

/-- If $f : X \to Y$ is an isometry and $Y$ meets $G$-comparison, then $X$ meets
$G$-comparison. -/
theorem MeetsComparison.of_isometry {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {f : X → Y} (hf : Isometry f) (hY : G.MeetsComparison Y) :
    G.MeetsComparison X := by
  intro x
  rcases hY (f ∘ x) with ⟨y, hy⟩
  exact ⟨y, hy.pullback_isometry hf⟩

end SimpleGraph

namespace IsometryEquiv

/-- Isometric equivalences between pseudometric spaces preserve $G$-comparison. -/
theorem meetsComparison_iff {V X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {G : SimpleGraph V} (e : X ≃ᵢ Y) :
    G.MeetsComparison X ↔ G.MeetsComparison Y :=
  ⟨SimpleGraph.MeetsComparison.of_isometry e.symm.isometry,
    SimpleGraph.MeetsComparison.of_isometry e.isometry⟩

end IsometryEquiv

namespace SimpleGraph

/-- Every real inner-product space meets $G$-comparison for every finite graph $G$. -/
theorem meetsComparison_of_innerProductSpace {V E : Type*} [Finite V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : SimpleGraph V} :
    G.MeetsComparison E :=
  meetsComparison_of_innerProductSpace_models fun x ↦ ⟨x, ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩⟩

/-- Every pseudometric space meets the graph comparison of the complete graph $\top$. -/
theorem meetsComparison_top {V X : Type*} [PseudoMetricSpace X] :
    (⊤ : SimpleGraph V).MeetsComparison X := fun _ ↦
  ⟨0, isComparisonModel_iff_ne.mpr
    ⟨fun _ _ _ ↦ by simp [dist_nonneg], fun _ _ hne hnadj ↦ (hnadj hne).elim⟩⟩

/-- Every pseudometric space meets $G$-comparison when the vertex type $V$ has at most one
element. -/
theorem meetsComparison_of_subsingleton_verts {V X : Type*} [Subsingleton V]
    [PseudoMetricSpace X] {G : SimpleGraph V} :
    G.MeetsComparison X := fun _ ↦
  ⟨0, isComparisonModel_iff_ne.mpr
    ⟨fun u v hadj ↦ (G.ne_of_adj hadj (Subsingleton.elim u v)).elim,
      fun u v hne _ ↦ (hne (Subsingleton.elim u v)).elim⟩⟩

/-- Every subsingleton pseudometric space meets $G$-comparison for every graph $G$. -/
theorem meetsComparison_of_subsingleton {V X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    {G : SimpleGraph V} :
    G.MeetsComparison X := fun x ↦
  ⟨0, ⟨fun u v _ ↦ by simp [Subsingleton.elim (x u) (x v)],
    fun u v _ ↦ by simp [Subsingleton.elim (x u) (x v)]⟩⟩

/-- Graph comparison passes to every induced subgraph `G.induce s`. -/
theorem MeetsComparison.induce {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (hG : G.MeetsComparison X) (s : Set V) :
    (G.induce s).MeetsComparison X := by
  intro x
  by_cases hs : Nonempty s
  · obtain ⟨u₀⟩ := hs
    classical
    let x' : V → X := fun v ↦ if hv : v ∈ s then x ⟨v, hv⟩ else x u₀
    have hx' : x' ∘ Subtype.val = x := by
      ext ⟨v, hv⟩
      simp [x', hv]
    rcases hG x' with ⟨y, hy⟩
    exact ⟨y ∘ Subtype.val, hx' ▸ hy.induce s⟩
  · have : IsEmpty s := not_nonempty_iff.mp hs
    exact ⟨0, ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

/-! ### Connected-Component Equivalence -/

private lemma one_le_abs_sub_of_ne {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hij : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm]
    exact (by linarith : 1 ≤ (j : ℝ) - (i : ℝ)).trans (le_abs_self _)
  · have hji : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact (by linarith : 1 ≤ (i : ℝ) - (j : ℝ)).trans (le_abs_self _)

/-- For a finite graph $G$, a pseudometric space $X$ meets $G$-comparison if and only if $X$ meets
the graph comparison of every connected component of $G$. -/
theorem meetsComparison_iff_forall_connectedComponent {V X : Type*} [Finite V]
    [PseudoMetricSpace X] {G : SimpleGraph V} :
    G.MeetsComparison X ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).MeetsComparison X := by
  refine ⟨fun hG c ↦ hG.induce c.supp, fun hc x ↦ ?_⟩
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.ConnectedComponent
  choose yc hyc using fun c : G.ConnectedComponent ↦ hc c (x ∘ Subtype.val)
  let y₀ : V → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ yc (G.connectedComponentMk u) ⟨u, rfl⟩
  have hy₀_eq : ∀ {c : G.ConnectedComponent} {u : V} (hu : G.connectedComponentMk u = c),
      y₀ u = yc c ⟨u, hu⟩ := by
    rintro _ u rfl
    rfl
  let e := Fintype.equivFin G.ConnectedComponent
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let D : ℝ := ∑ u : V, ∑ v : V, dist (x u) (x v)
  let M : ℝ := ∑ u : V, ‖y₀ u‖
  have hD_le : ∀ u v : V, dist (x u) (x v) ≤ D := fun u v ↦
    (Finset.single_le_sum (f := fun v' ↦ dist (x u) (x v')) (fun _ _ ↦ dist_nonneg)
      (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun u' ↦ ∑ v' : V, dist (x u') (x v'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ u))
  have hM_le : ∀ u : V, ‖y₀ u‖ ≤ M := fun u ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R : ℝ := D + 2 * M + 1
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; linarith
  let idx : V → ℕ := fun u ↦ (e (G.connectedComponentMk u)).val
  let y : V → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ y₀ u + ((idx u : ℝ) * R) • e₀
  have hsame : ∀ {u v : V} (hc_eq : G.connectedComponentMk u = G.connectedComponentMk v),
      dist (y u) (y v) = dist (yc (G.connectedComponentMk u) ⟨u, rfl⟩)
        (yc (G.connectedComponentMk u) ⟨v, hc_eq.symm⟩) := by
    intro u v hc_eq
    have hidx : idx u = idx v := congrArg (fun c ↦ (e c).val) hc_eq
    have hy_sub : y u - y v = y₀ u - y₀ v := by
      simp only [y, hidx, add_sub_add_right_eq_sub]
    rw [dist_eq_norm, hy_sub, ← dist_eq_norm, hy₀_eq rfl, hy₀_eq hc_eq.symm]
  refine ⟨y, ⟨fun u v hadj ↦ ?_, fun u v hnadj ↦ ?_⟩⟩
  · have hc_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    rw [hsame hc_eq]
    exact (hyc (G.connectedComponentMk u)).1 ⟨u, rfl⟩ ⟨v, hc_eq.symm⟩ hadj
  · by_cases hc_eq : G.connectedComponentMk u = G.connectedComponentMk v
    · rw [hsame hc_eq]
      exact (hyc (G.connectedComponentMk u)).2 ⟨u, rfl⟩ ⟨v, hc_eq.symm⟩ hnadj
    · have hij : idx u ≠ idx v := Fin.val_ne_of_ne (e.injective.ne hc_eq)
      have habs : 1 ≤ |(idx u : ℝ) - (idx v : ℝ)| := one_le_abs_sub_of_ne hij
      let Δ : lp (fun _ : ℕ ↦ ℝ) 2 := (((idx u : ℝ) - (idx v : ℝ)) * R) • e₀
      have hΔ_eq : Δ = (y u - y v) + (y₀ v - y₀ u) := by
        simp only [Δ, y, sub_mul, sub_smul]
        abel
      have hΔ_norm : R ≤ ‖Δ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR_nonneg, he₀_norm, mul_one]
        nlinarith
      have htri : ‖Δ‖ ≤ dist (y u) (y v) + ‖y₀ v‖ + ‖y₀ u‖ := by
        rw [hΔ_eq, dist_eq_norm]
        linarith [norm_add_le (y u - y v) (y₀ v - y₀ u), norm_sub_le (y₀ v) (y₀ u)]
      have hxu := hD_le u v
      have hyu := hM_le u
      have hyv := hM_le v
      dsimp only [R] at hΔ_norm
      linarith

end SimpleGraph
