module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeProductEmbedding
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Topology.MetricSpace.Length

/-!
# Metric Trees, Finite Tree-Product Embeddings, and Planar Obstructions

Metric trees ($\mathbb{R}$-trees) are geodesic metric spaces that are Gromov $0$-hyperbolic.
This module defines `Metric.IsRealTree`, the arbitrary-valence branching metric star tree
`Metric.StarTree`, quantitative (`Metric.AdmitsTreeProductEmbeddingWith`) and qualitative
(`Metric.AdmitsTreeProductEmbedding`) quasi-isometric embeddings into finite $\ell^\infty$
products of nonempty metric trees, proves the planar obstruction barring any quasi-isometric
embedding of $\mathbb{R} \times \mathbb{R}$ into a single metric tree, establishes rank padding,
composition pullback, uniform finite-family stabilization, and zero-rank sharpness, and proves
the Bell–Fujiwara–Buyalo tree-product embedding theorem for countable tight-geodesic graphs
together with its corollaries, base-case witnesses, and hypothesis-sharpness counterexamples.

## Main declarations

- `Metric.IsRealTree`, `Metric.isRealTree_iff`, `Metric.isRealTree_real`, `Real.instIsRealTree`,
  `ULift.instIsRealTree`, `IsometryEquiv.isRealTree_iff`: metric trees and isometric invariance.
- `Metric.StarTree`, `Metric.StarTree.center`, `Metric.StarTree.spoke`,
  `Metric.instMetricSpaceStarTree`, `Metric.instIsGeodesicSpaceStarTree`,
  `Metric.instIsRealTreeStarTree`: arbitrary-valence branching metric star trees.
- `Metric.AdmitsTreeProductEmbeddingWith`, `Metric.AdmitsTreeProductEmbedding`: quantitative and
  qualitative quasi-isometric embeddings into $\ell^\infty$ products of $m$ nonempty metric trees.
- `Metric.admitsTreeProductEmbeddingWith_one_real`,
  `Metric.admitsTreeProductEmbeddingWith_two_prod_real`: rank-$1$ and rank-$2$ witnesses.
- `Metric.not_isRealTree_prod_real`,
  `Metric.not_isQuasiIsometricEmbedding_prod_real_of_isRealTree`,
  `Metric.not_admitsTreeProductEmbedding_one_prod_real`,
  `Metric.not_admitsTreeProductEmbedding_zero_of_unbounded`,
  `Metric.not_admitsTreeProductEmbedding_zero_real`: planar single-tree and zero-rank obstructions.
- `Metric.AdmitsTreeProductEmbeddingWith.mono`, `Metric.AdmitsTreeProductEmbedding.mono`,
  `Metric.AdmitsTreeProductEmbeddingWith.comp_isQuasiIsometricEmbedding`: rank monotonicity and
  quasi-isometric pullback.
- `Metric.exists_uniform_treeProduct_of_finite`,
  `Metric.exists_uniform_piece_treeProduct_of_finite`: uniform finite-family stabilization.
- `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding`: Bell–Fujiwara–Buyalo
  tree-product embedding theorem for countable tight-geodesic graphs.
- `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbeddingWith`,
  `SimpleGraph.exists_uniform_treeProduct_of_finite_hasTightGeodesics`,
  `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding_of_isQuasiIsometricEmbedding`:
  quantitative, uniform finite-family, and quasi-isometric pullback corollaries.
- `SimpleGraph.admitsTreeProductEmbeddingWith_addCayley_int_singleton_one`,
  `SimpleGraph.starGraph_dist_eq_one_of_adj`, `SimpleGraph.starGraph_dist_eq_two_of_ne_center`,
  `SimpleGraph.hasTightGeodesics_starGraph`, `SimpleGraph.admitsTreeProductEmbeddingWith_starGraph`,
  `SimpleGraph.admitsTreeProductEmbeddingWith_starGraph_nat`,
  `SimpleGraph.admitsTreeProductEmbeddingWith_addCayley_int_prod`,
  `SimpleGraph.not_admitsTreeProductEmbedding_zero_addCayley_int_singleton_one`,
  `SimpleGraph.not_admitsTreeProductEmbedding_one_addCayley_int_prod`: base-case witnesses
  (locally finite line tree, arbitrary and countable infinite-valence stars, planar integer grid)
  and rank/hypothesis sharpness obstructions.

## References

* Katrin Tent, *On universal‐homogeneous hyperbolic graphs and spaces and their isometry
  groups*, arXiv:2502.14813 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Metric

/-- A metric space $T$ is a *metric tree* (or *$\mathbb{R}$-tree*) if it is geodesic
(`TauCeti.IsGeodesicSpace T`) and Gromov $0$-hyperbolic (`Metric.IsGromovHyperbolicWith 0 T`). -/
class IsRealTree (T : Type*) [MetricSpace T] : Prop extends TauCeti.IsGeodesicSpace T where
  /-- Every four-tuple in a metric tree satisfies Gromov's $0$-hyperbolic inequality. -/
  isGromovHyperbolicWith_zero : IsGromovHyperbolicWith 0 T

/-- Characterization of `Metric.IsRealTree` via `TauCeti.IsGeodesicSpace` and $0$-hyperbolicity. -/
@[simp, grind =]
theorem isRealTree_iff (T : Type*) [MetricSpace T] :
    IsRealTree T ↔ TauCeti.IsGeodesicSpace T ∧ IsGromovHyperbolicWith 0 T :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.isGromovHyperbolicWith_zero⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGeodesicSpace := h₁, isGromovHyperbolicWith_zero := h₂ }⟩

/-- Every metric tree is Gromov hyperbolic. -/
instance instIsGromovHyperbolicOfIsRealTree (T : Type*) [MetricSpace T] [IsRealTree T] :
    IsGromovHyperbolic T := (IsRealTree.isGromovHyperbolicWith_zero (T := T)).isGromovHyperbolic

/-- Ultrametric Gromov-product inequality $\min((x \mid y)_w, (y \mid z)_w) \le (x \mid z)_w$. -/
theorem IsRealTree.min_le_gromovProduct {T : Type*} [MetricSpace T] [IsRealTree T] (w x y z : T) :
    min (gromovProduct w x y) (gromovProduct w y z) ≤ gromovProduct w x z := by
  simpa only [sub_zero] using
    (IsRealTree.isGromovHyperbolicWith_zero (T := T)).le_gromovProduct w x y z

/-- Every pair $x, y$ in a metric tree admits a geodesic midpoint $m$ with $(x \mid y)_m = 0$. -/
theorem IsRealTree.exists_midpoint {T : Type*} [MetricSpace T] [IsRealTree T] (x y : T) :
    ∃ m : T, dist m x = dist x y / 2 ∧ dist m y = dist x y / 2 ∧ gromovProduct m x y = 0 := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (γ (1 / 2)) x = dist x y / 2 := by rw [dist_comm, hγ.dist_source_apply hmem]; ring
  have hy : dist (γ (1 / 2)) y = dist x y / 2 := by rw [hγ.dist_apply_target hmem]; ring
  exact ⟨γ (1 / 2), hx, hy, by rw [gromovProduct_eq, hx, hy]; ring⟩

/-- Along any chain $u_0, \dots, u_n$ ($n \ge 1$) in a metric tree, some consecutive pair satisfies
$(u_j \mid u_{j+1})_w \le (u_0 \mid u_n)_w$. -/
theorem IsRealTree.exists_gromovProduct_le {T : Type*} [MetricSpace T] [IsRealTree T]
    (w : T) (u : ℕ → T) {n : ℕ} (hn : 1 ≤ n) :
    ∃ j < n, gromovProduct w (u j) (u (j + 1)) ≤ gromovProduct w (u 0) (u n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, Nat.zero_lt_one, le_rfl⟩
    · obtain ⟨j, hj, hle⟩ := ih (Nat.pos_of_ne_zero hk0)
      rcases min_le_iff.mp (IsRealTree.min_le_gromovProduct w (u 0) (u k) (u (k + 1))) with h₁ | h₂
      · exact ⟨j, Nat.lt_succ_of_lt hj, hle.trans h₁⟩
      · exact ⟨k, Nat.lt_succ_self k, h₂⟩

/-- Transport of `Metric.IsRealTree` along an isometric equivalence. -/
theorem IsRealTree.of_isometryEquiv {T₁ T₂ : Type*} [MetricSpace T₁] [MetricSpace T₂]
    [IsRealTree T₁] (e : T₁ ≃ᵢ T₂) : IsRealTree T₂ where
  toIsGeodesicSpace := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  isGromovHyperbolicWith_zero :=
    e.isGromovHyperbolicWith_iff.mp (IsRealTree.isGromovHyperbolicWith_zero (T := T₁))

/-- Isometric equivalences preserve the metric-tree property. -/
theorem _root_.IsometryEquiv.isRealTree_iff {T₁ T₂ : Type*} [MetricSpace T₁] [MetricSpace T₂]
    (e : T₁ ≃ᵢ T₂) : IsRealTree T₁ ↔ IsRealTree T₂ :=
  ⟨fun _ ↦ IsRealTree.of_isometryEquiv e, fun _ ↦ IsRealTree.of_isometryEquiv e.symm⟩

/-- The Euclidean real line $\mathbb{R}$ is a metric tree. -/
theorem isRealTree_real : IsRealTree ℝ := ⟨isGromovHyperbolicWith_zero_real⟩

/-- Typeclass instance witnessing that $\mathbb{R}$ is a metric tree. -/
instance _root_.Real.instIsRealTree : IsRealTree ℝ := isRealTree_real

/-- Universe-lifted metric trees remain metric trees. -/
instance _root_.ULift.instIsRealTree.{v, u} (T : Type u) [MetricSpace T] [IsRealTree T] :
    IsRealTree (ULift.{v} T) :=
  .of_isometryEquiv { Equiv.ulift.symm with isometry_toFun := .of_dist_eq fun _ _ ↦ rfl }

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ is not a metric tree. -/
theorem not_isRealTree_prod_real : ¬ IsRealTree (ℝ × ℝ) :=
  fun _ ↦ not_isGromovHyperbolic_prod_real inferInstance

section TreeProductEmbedding

universe u

/-- A pseudometric space $X$ in `Type u` admits a rank-$m$ $(L, C)$-quasi-isometric
metric-tree-product embedding if it $(L, C)$-quasi-isometrically embeds into an $\ell^\infty$
product $\prod_{j < m} T_j$ of nonempty metric trees in `Type u`. -/
@[expose] def AdmitsTreeProductEmbeddingWith (m : ℕ) (L C : ℝ) (X : Type u)
    [PseudoMetricSpace X] : Prop :=
  ∃ (T : Fin m → Type u) (instT : ∀ j, MetricSpace (T j)) (_ : ∀ j, Nonempty (T j))
    (_ : ∀ j, @IsRealTree (T j) (instT j)) (f : X → ∀ j : Fin m, T j),
    @IsQuasiIsometricEmbedding X (∀ j : Fin m, T j) _
      (@pseudoMetricSpacePi (Fin m) T _ fun j ↦ (instT j).toPseudoMetricSpace) L C f

/-- A pseudometric space $X$ admits a rank-$m$ metric-tree-product embedding if it admits a
rank-$m$ $(L, C)$ metric-tree-product embedding for some $L, C \in \mathbb{R}$. -/
@[expose] def AdmitsTreeProductEmbedding (m : ℕ) (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∃ L C : ℝ, AdmitsTreeProductEmbeddingWith.{u} m L C X

/-- Definitional unfolding of `Metric.AdmitsTreeProductEmbeddingWith`. -/
theorem admitsTreeProductEmbeddingWith_def (m : ℕ) (L C : ℝ) (X : Type u) [PseudoMetricSpace X] :
    AdmitsTreeProductEmbeddingWith.{u} m L C X =
      ∃ (T : Fin m → Type u) (instT : ∀ j, MetricSpace (T j)) (_ : ∀ j, Nonempty (T j))
        (_ : ∀ j, @IsRealTree (T j) (instT j)) (f : X → ∀ j : Fin m, T j),
        @IsQuasiIsometricEmbedding X (∀ j : Fin m, T j) _
          (@pseudoMetricSpacePi (Fin m) T _ fun j ↦ (instT j).toPseudoMetricSpace) L C f := rfl

/-- Characterization of `Metric.AdmitsTreeProductEmbeddingWith`. -/
@[simp, grind =]
theorem admitsTreeProductEmbeddingWith_iff {m : ℕ} {L C : ℝ} {X : Type u} [PseudoMetricSpace X] :
    AdmitsTreeProductEmbeddingWith.{u} m L C X ↔
      ∃ (T : Fin m → Type u) (instT : ∀ j, MetricSpace (T j)) (_ : ∀ j, Nonempty (T j))
        (_ : ∀ j, @IsRealTree (T j) (instT j)) (f : X → ∀ j : Fin m, T j),
        @IsQuasiIsometricEmbedding X (∀ j : Fin m, T j) _
          (@pseudoMetricSpacePi (Fin m) T _ fun j ↦ (instT j).toPseudoMetricSpace) L C f := Iff.rfl

/-- Definitional unfolding of `Metric.AdmitsTreeProductEmbedding`. -/
theorem admitsTreeProductEmbedding_def (m : ℕ) (X : Type u) [PseudoMetricSpace X] :
    AdmitsTreeProductEmbedding.{u} m X =
      ∃ L C : ℝ, AdmitsTreeProductEmbeddingWith.{u} m L C X := rfl

/-- Characterization of `Metric.AdmitsTreeProductEmbedding`. -/
@[simp, grind =]
theorem admitsTreeProductEmbedding_iff {m : ℕ} {X : Type u} [PseudoMetricSpace X] :
    AdmitsTreeProductEmbedding.{u} m X ↔ ∃ L C : ℝ, AdmitsTreeProductEmbeddingWith.{u} m L C X :=
  Iff.rfl

section API

variable {m l : ℕ} {L L' C C' L₀ C₀ : ℝ} {P X : Type u} [PseudoMetricSpace P] [PseudoMetricSpace X]

/-- Packages an $(L, C)$-quasi-isometric embedding into $\prod_{j < m} T_j$. -/
theorem AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding {T : Fin m → Type u}
    [∀ j, MetricSpace (T j)] [∀ j, Nonempty (T j)] [∀ j, IsRealTree (T j)]
    {f : X → ∀ j : Fin m, T j} (hf : IsQuasiIsometricEmbedding L C f) :
    AdmitsTreeProductEmbeddingWith.{u} m L C X := ⟨T, inferInstance, ‹_›, ‹_›, f, hf⟩

/-- Multiplicative constant lower bound $1 \le L$ for `AdmitsTreeProductEmbeddingWith`. -/
theorem AdmitsTreeProductEmbeddingWith.one_le (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) :
    1 ≤ L := by obtain ⟨T, instT, -, -, f, hf⟩ := h; let _ := instT; exact hf.one_le

/-- Positivity $0 < L$ of the multiplicative constant in `AdmitsTreeProductEmbeddingWith`. -/
theorem AdmitsTreeProductEmbeddingWith.pos (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) :
    0 < L := zero_lt_one.trans_le h.one_le

/-- Nonnegativity $0 \le C$ of the additive constant in `AdmitsTreeProductEmbeddingWith`. -/
theorem AdmitsTreeProductEmbeddingWith.nonneg (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) :
    0 ≤ C := by obtain ⟨T, instT, -, -, f, hf⟩ := h; let _ := instT; exact hf.nonneg

/-- Forgets the distortion constants $(L, C)$ to yield `AdmitsTreeProductEmbedding`. -/
theorem AdmitsTreeProductEmbeddingWith.admitsTreeProductEmbedding
    (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) : AdmitsTreeProductEmbedding.{u} m X :=
  ⟨L, C, h⟩

/-- Monotonicity of `AdmitsTreeProductEmbeddingWith` in the distortion parameters $(L, C)$. -/
theorem AdmitsTreeProductEmbeddingWith.mono_params
    (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) (hL : L ≤ L') (hC : C ≤ C') :
    AdmitsTreeProductEmbeddingWith.{u} m L' C' X := by
  obtain ⟨T, instT, hne, htree, f, hf⟩ := h; let _ := instT
  exact ⟨T, instT, hne, htree, f, hf.mono hL hC⟩

/-- Pullback of `AdmitsTreeProductEmbeddingWith` along an $(L_0, C_0)$-quasi-isometric embedding
$g : P \to X$, yielding constants $(L L_0, L C_0 + C)$. -/
theorem AdmitsTreeProductEmbeddingWith.comp_isQuasiIsometricEmbedding
    (hX : AdmitsTreeProductEmbeddingWith.{u} m L C X) {g : P → X}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) :
    AdmitsTreeProductEmbeddingWith.{u} m (L * L₀) (L * C₀ + C) P := by
  obtain ⟨T, instT, hne, htree, f, hf⟩ := hX; let _ := instT
  exact ⟨T, instT, hne, htree, f ∘ g, by simpa only [mul_comm L₀ L] using hf.comp hg⟩

/-- Pullback of qualitative `AdmitsTreeProductEmbedding` along any quasi-isometric embedding. -/
theorem AdmitsTreeProductEmbedding.comp_isQuasiIsometricEmbedding
    (hX : AdmitsTreeProductEmbedding.{u} m X) {g : P → X}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) : AdmitsTreeProductEmbedding.{u} m P :=
  let ⟨L, C, hX⟩ := hX; ⟨L * L₀, L * C₀ + C, hX.comp_isQuasiIsometricEmbedding hg⟩

/-- Isometric equivalences within `Type u` preserve `AdmitsTreeProductEmbeddingWith`. -/
theorem _root_.IsometryEquiv.admitsTreeProductEmbeddingWith_iff (e : P ≃ᵢ X) :
    AdmitsTreeProductEmbeddingWith.{u} m L C P ↔ AdmitsTreeProductEmbeddingWith.{u} m L C X :=
  ⟨fun hP ↦ by simpa only [mul_one, mul_zero, zero_add] using
      hP.comp_isQuasiIsometricEmbedding e.symm.isometry.isQuasiIsometricEmbedding,
    fun hX ↦ by simpa only [mul_one, mul_zero, zero_add] using
      hX.comp_isQuasiIsometricEmbedding e.isometry.isQuasiIsometricEmbedding⟩

/-- Isometric equivalences within `Type u` preserve `AdmitsTreeProductEmbedding`. -/
theorem _root_.IsometryEquiv.admitsTreeProductEmbedding_iff (e : P ≃ᵢ X) :
    AdmitsTreeProductEmbedding.{u} m P ↔ AdmitsTreeProductEmbedding.{u} m X :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ e.admitsTreeProductEmbeddingWith_iff

private abbrev padTreeType (T : Fin m → Type u) : Fin (m + 1) → Type u := Fin.cases (ULift.{u} ℝ) T

@[instance_reducible]
private def padTreeMetricSpace {T : Fin m → Type u} (instT : ∀ j, MetricSpace (T j)) :
    ∀ k, MetricSpace (padTreeType T k) :=
  Fin.cases (inferInstance : MetricSpace (ULift.{u} ℝ)) instT

private lemma padTreeIsRealTree {T : Fin m → Type u} (instT : ∀ j, MetricSpace (T j))
    (htree : ∀ j, @IsRealTree (T j) (instT j)) :
    ∀ k, @IsRealTree (padTreeType T k) (padTreeMetricSpace instT k) :=
  Fin.cases (inferInstance : IsRealTree (ULift.{u} ℝ)) htree

private abbrev padTreeTuple {T : Fin m → Type u} (p : ∀ j : Fin m, T j) :
    ∀ k : Fin (m + 1), padTreeType T k := Fin.cases (ULift.up (0 : ℝ)) p

private lemma AdmitsTreeProductEmbeddingWith.succ
    (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) :
    AdmitsTreeProductEmbeddingWith.{u} (m + 1) L C X := by
  obtain ⟨T, instT, hne, htree, f, hf⟩ := h; let _ := instT
  let _ : ∀ k, MetricSpace (padTreeType T k) := padTreeMetricSpace instT
  have hpad : Isometry (padTreeTuple (T := T)) := Isometry.of_dist_eq fun p q ↦ le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr <| Fin.cases
      (by have h0 : padTreeTuple p 0 = padTreeTuple q 0 := rfl
          rw [h0, dist_self]; exact dist_nonneg)
      fun j ↦ dist_le_pi_dist p q j)
    ((dist_pi_le_iff dist_nonneg).mpr fun j ↦
      dist_le_pi_dist (padTreeTuple p) (padTreeTuple q) j.succ)
  exact ⟨padTreeType T, padTreeMetricSpace instT, Fin.cases ⟨ULift.up 0⟩ hne,
    padTreeIsRealTree instT htree, padTreeTuple ∘ f,
    by simpa only [mul_one, one_mul, add_zero] using hpad.isQuasiIsometricEmbedding.comp hf⟩

/-- Rank monotonicity of `AdmitsTreeProductEmbeddingWith` for $m \le l$ with identical $(L, C)$. -/
theorem AdmitsTreeProductEmbeddingWith.mono
    (h : AdmitsTreeProductEmbeddingWith.{u} m L C X) (hml : m ≤ l) :
    AdmitsTreeProductEmbeddingWith.{u} l L C X := by
  induction hml with | refl => exact h | step _ ih => exact ih.succ

/-- Rank monotonicity of qualitative `AdmitsTreeProductEmbedding` for $m \le l$. -/
theorem AdmitsTreeProductEmbedding.mono
    (h : AdmitsTreeProductEmbedding.{u} m X) (hml : m ≤ l) : AdmitsTreeProductEmbedding.{u} l X :=
  let ⟨L, C, h⟩ := h; ⟨L, C, h.mono hml⟩

end API

/-- Uniform rank and constant padding for finite families of spaces admitting positive-rank
metric-tree-product embeddings. -/
theorem exists_uniform_treeProduct_of_finite {ι : Type*} [Finite ι]
    {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)]
    (hX : ∀ i, ∃ m : ℕ, 0 < m ∧ AdmitsTreeProductEmbedding.{u} m (X i)) :
    ∃ (l : ℕ) (L C : ℝ), 0 < l ∧ 1 ≤ L ∧ 0 ≤ C ∧
      ∀ i, AdmitsTreeProductEmbeddingWith.{u} l L C (X i) := by
  classical
  cases nonempty_fintype ι; choose m _ hemb0 using hX; choose L C hemb using hemb0
  let sm : Finset ℕ := insert 1 (Finset.univ.image m)
  let sL : Finset ℝ := insert 1 (Finset.univ.image L)
  let sC : Finset ℝ := insert 0 (Finset.univ.image C)
  refine ⟨sm.max' (Finset.insert_nonempty _ _), sL.max' (Finset.insert_nonempty _ _),
    sC.max' (Finset.insert_nonempty _ _),
    Nat.lt_of_lt_of_le Nat.zero_lt_one (sm.le_max' 1 (Finset.mem_insert_self _ _)),
    sL.le_max' 1 (Finset.mem_insert_self _ _), sC.le_max' 0 (Finset.mem_insert_self _ _),
    fun i ↦ ((hemb i).mono (sm.le_max' (m i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m (Finset.mem_univ i))))).mono_params
      (sL.le_max' (L i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i))))
      (sC.le_max' (C i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C (Finset.mem_univ i))))⟩

/-- Uniform piece-to-ambient tree-product pullback for a finite target family $(X_i)_{i \in \iota}$
and an arbitrary piece family $(P_y)_{y \in Y}$ with uniform $(L_0, C_0)$-quasi-isometric
embeddings $g_y : P_y \to X_{\mu(y)}$. -/
theorem exists_uniform_piece_treeProduct_of_finite {ι Y : Type*} [Finite ι]
    {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)]
    {P : Y → Type u} [∀ y, PseudoMetricSpace (P y)] {μ : Y → ι} {L₀ C₀ : ℝ}
    {g : ∀ y, P y → X (μ y)} (hX : ∀ i, ∃ m : ℕ, 0 < m ∧ AdmitsTreeProductEmbedding.{u} m (X i))
    (hg : ∀ y, IsQuasiIsometricEmbedding L₀ C₀ (g y)) :
    ∃ (l : ℕ) (L C : ℝ), 0 < l ∧ 1 ≤ L ∧ 0 ≤ C ∧
      (∀ i, AdmitsTreeProductEmbeddingWith.{u} l L C (X i)) ∧
      (∀ y, AdmitsTreeProductEmbeddingWith.{u} l (L * L₀) (L * C₀ + C) (P y)) :=
  let ⟨l, L, C, hl, hL, hC, hXu⟩ := exists_uniform_treeProduct_of_finite hX
  ⟨l, L, C, hl, hL, hC, hXu, fun y ↦ (hXu (μ y)).comp_isQuasiIsometricEmbedding (hg y)⟩

end TreeProductEmbedding

/-- The real line $\mathbb{R}$ embeds isometrically ($(1, 0)$-quasi-isometrically) of rank $1$. -/
theorem admitsTreeProductEmbeddingWith_one_real : AdmitsTreeProductEmbeddingWith 1 1 0 ℝ :=
  AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (Isometry.of_dist_eq fun x y : ℝ ↦ dist_pi_const x y).isQuasiIsometricEmbedding

/-- The real line $\mathbb{R}$ admits a rank-$1$ metric-tree-product embedding. -/
theorem admitsTreeProductEmbedding_one_real : AdmitsTreeProductEmbedding 1 ℝ :=
  admitsTreeProductEmbeddingWith_one_real.admitsTreeProductEmbedding

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ embeds isometrically of rank $2$. -/
theorem admitsTreeProductEmbeddingWith_two_prod_real :
    AdmitsTreeProductEmbeddingWith 2 1 0 (ℝ × ℝ) := by
  let f : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ Fin.cases p.1 (fun _ ↦ p.2)
  refine AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (Isometry.of_dist_eq (f := f) fun p q ↦ ?_).isQuasiIsometricEmbedding
  rw [Prod.dist_eq]
  exact le_antisymm
    ((dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr <|
      Fin.cases (le_max_left _ _) fun _ ↦ le_max_right _ _)
    (max_le (dist_le_pi_dist (f p) (f q) 0) (dist_le_pi_dist (f p) (f q) 1))

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ embeds of rank $2$. -/
theorem admitsTreeProductEmbedding_two_prod_real : AdmitsTreeProductEmbedding 2 (ℝ × ℝ) :=
  admitsTreeProductEmbeddingWith_two_prod_real.admitsTreeProductEmbedding

private def upperPerim (k i : ℕ) : ℝ × ℝ :=
  ((min (i - k) (2 * k) : ℕ) - (k : ℝ), (min (min i (4 * k - i)) k : ℕ))

private lemma abs_nat_sub_le_one {a b : ℕ} (h₁ : a ≤ b + 1) (h₂ : b ≤ a + 1) :
    |((a : ℝ) - (b : ℝ))| ≤ 1 :=
  abs_le.mpr ⟨by linarith [show (b : ℝ) ≤ (a : ℝ) + 1 by exact_mod_cast h₂],
    by linarith [show (a : ℝ) ≤ (b : ℝ) + 1 by exact_mod_cast h₁]⟩

private lemma upperPerim_snd_cases {k i : ℕ} (hi : i ≤ 4 * k) :
    (upperPerim k i).2 = dist (upperPerim k i) (-(k : ℝ), 0) ∨ (upperPerim k i).2 = (k : ℝ) ∨
      (upperPerim k i).2 = dist (upperPerim k i) ((k : ℝ), 0) := by
  by_cases hik : i ≤ k
  · left; simp only [upperPerim, show min (i - k) (2 * k) = 0 by omega,
      show min (min i (4 * k - i)) k = i by omega, Nat.cast_zero, zero_sub, Prod.dist_eq,
      dist_self, Real.dist_eq, sub_zero, Nat.abs_cast, max_eq_right (Nat.cast_nonneg i)]
  · by_cases hi3 : i ≤ 3 * k
    · right; left; simp only [upperPerim, show min (min i (4 * k - i)) k = k by omega]
    · right; right; have hx : ((2 * k : ℕ) : ℝ) - (k : ℝ) = (k : ℝ) := by push_cast; ring
      simp only [upperPerim, show min (i - k) (2 * k) = 2 * k by omega,
        show min (min i (4 * k - i)) k = 4 * k - i by omega, hx, Prod.dist_eq, dist_self,
        Real.dist_eq, sub_zero, Nat.abs_cast, max_eq_right (Nat.cast_nonneg _)]

private lemma exists_upperPerim_near_midpoint {T : Type*} [MetricSpace T] [IsRealTree T]
    {L C : ℝ} {f : ℝ × ℝ → T} (hf : IsQuasiIsometricEmbedding L C f) {k : ℕ} (hk : 1 ≤ k)
    {m : T} (hma : dist m (f (-(k : ℝ), 0)) = dist (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) / 2)
    (hmb : dist m (f ((k : ℝ), 0)) = dist (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) / 2)
    (hgp : gromovProduct m (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) = 0) :
    ∃ u : ℝ × ℝ, dist m (f u) ≤ L + C ∧
      2 * (k : ℝ) - 2 * L ^ 2 - 5 * L * C ≤ 2 * L ^ 2 * u.2 := by
  have hLpos : 0 < L := hf.pos
  obtain ⟨j, hj, hjgp⟩ :=
    IsRealTree.exists_gromovProduct_le m (fun i ↦ f (upperPerim k i)) (by omega : 1 ≤ 4 * k)
  have hu4 : upperPerim k (4 * k) = ((k : ℝ), 0) := by
    simp only [upperPerim, show min (4 * k - k) (2 * k) = 2 * k by omega, Nat.sub_self, min_zero,
      zero_min, Nat.cast_zero]; ext <;> push_cast <;> ring
  rw [show upperPerim k 0 = (-(k : ℝ), 0) by simp [upperPerim], hu4, hgp] at hjgp
  let u : ℝ × ℝ := upperPerim k (j + 1)
  have hstep : dist (upperPerim k j) u ≤ 1 := by
    simp only [u, upperPerim, Prod.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
    exact max_le (abs_nat_sub_le_one (by omega) (by omega))
      (abs_nat_sub_le_one (by omega) (by omega))
  have hmu : dist m (f u) ≤ L + C := by
    linarith [gromovProduct_eq m (f (upperPerim k j)) (f u),
      (dist_nonneg : 0 ≤ dist m (f (upperPerim k j))), hjgp, hf.dist_le (upperPerim k j) u,
      mul_le_mul_of_nonneg_left hstep hLpos.le]
  have hdab : dist ((-(k : ℝ), (0 : ℝ))) ((k : ℝ), 0) = 2 * (k : ℝ) := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]; rw [show -(k : ℝ) - (k : ℝ) = -(2 * (k : ℝ))
      by ring, abs_neg, abs_of_nonneg (by positivity), max_eq_left (by positivity)]
  have hfab : 2 * (k : ℝ) - L * C ≤ L * dist (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) := by
    have hlo := hf.le_dist (-(k : ℝ), 0) ((k : ℝ), 0); rw [hdab] at hlo
    linarith [mul_le_mul_of_nonneg_left hlo hLpos.le,
      mul_inv_cancel_left₀ hLpos.ne' (2 * (k : ℝ))]
  have hbd : ∀ p : ℝ × ℝ, dist m (f p) = dist (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) / 2 →
      2 * (k : ℝ) - 2 * L ^ 2 - 5 * L * C ≤ 2 * L ^ 2 * dist u p := fun p hmp ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (show dist (f (-(k : ℝ), 0)) (f ((k : ℝ), 0)) ≤
      2 * L * dist u p + 2 * L + 4 * C by linarith [dist_triangle m (f u) (f p), hf.dist_le u p])
      hLpos.le]
  refine ⟨u, hmu, ?_⟩
  rcases upperPerim_snd_cases (Nat.succ_le_of_lt hj) with hu_a | hu_k | hu_b
  · exact hu_a ▸ hbd (-(k : ℝ), 0) hma
  · change _ ≤ 2 * L ^ 2 * (upperPerim k (j + 1)).2; rw [hu_k]
    have hL2 : 2 * (k : ℝ) ≤ 2 * L ^ 2 * (k : ℝ) := by
      have h1 : 1 ≤ L ^ 2 := by nlinarith [hf.one_le]
      nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) k)]
    linarith [show 1 ≤ L ^ 2 by nlinarith [hf.one_le], mul_nonneg hLpos.le hf.nonneg]
  · exact hu_b ▸ hbd ((k : ℝ), 0) hmb

/-- No map $\mathbb{R} \times \mathbb{R} \to T$ into a metric tree is $(L, C)$-quasi-isometric. -/
theorem not_isQuasiIsometricEmbedding_prod_real_of_isRealTree
    {T : Type*} [MetricSpace T] [IsRealTree T] (L C : ℝ) (f : ℝ × ℝ → T) :
    ¬ IsQuasiIsometricEmbedding L C f := by
  intro hf
  have hL : 1 ≤ L := hf.one_le
  have hLpos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg
  let B : ℝ := 2 * L ^ 4 + 3 * L ^ 3 * C + L ^ 2 + 3 * L * C
  let k : ℕ := ⌈B⌉₊ + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 ⌈B⌉₊
  have hk_gt : B < (k : ℝ) := by dsimp only [k]; push_cast; linarith [Nat.le_ceil B]
  obtain ⟨m, hma, hmb, hgp⟩ := IsRealTree.exists_midpoint (f (-(k : ℝ), 0)) (f ((k : ℝ), 0))
  obtain ⟨u, hmu, hu_y⟩ := exists_upperPerim_near_midpoint hf hk hma hmb hgp
  let σ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hσ : Isometry σ := Isometry.of_dist_eq fun p q ↦ by
    simp only [σ, Prod.dist_eq, Real.dist_eq]; rw [show -p.2 - -q.2 = -(p.2 - q.2) by ring, abs_neg]
  have hfσ : IsQuasiIsometricEmbedding L C (f ∘ σ) := by
    simpa only [one_mul, mul_zero, zero_add] using hf.comp hσ.isQuasiIsometricEmbedding
  have hσa : (f ∘ σ) (-(k : ℝ), 0) = f (-(k : ℝ), 0) := by simp [σ]
  have hσb : (f ∘ σ) ((k : ℝ), 0) = f ((k : ℝ), 0) := by simp [σ]
  obtain ⟨u', hmu', hu'_y⟩ := exists_upperPerim_near_midpoint hfσ hk
    (by rwa [hσa, hσb]) (by rwa [hσa, hσb]) (by rwa [hσa, hσb])
  let v : ℝ × ℝ := σ u'
  have htri := dist_triangle (f u) m (f v); rw [dist_comm (f u) m] at htri
  have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist u v ≤ 2 * L + 3 * C by
    linarith [hf.le_dist u v, show dist m (f v) ≤ L + C from hmu']) hLpos.le
  rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
  have huv : u.2 - v.2 ≤ 2 * L ^ 2 + 3 * L * C := ((le_abs_self _).trans
    (show |u.2 - v.2| ≤ dist u v by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _)).trans
    (by linarith)
  have hcomb := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 2 * L ^ 2)
  have hv_y : 2 * (k : ℝ) - 2 * L ^ 2 - 5 * L * C ≤ -2 * L ^ 2 * v.2 := by
    dsimp only [v, σ]; linarith
  nlinarith [show 0 ≤ L ^ 3 * C by positivity, show 0 ≤ L ^ 4 by positivity]

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ has no rank-$1$ $(L, C)$ embedding. -/
theorem not_admitsTreeProductEmbeddingWith_one_prod_real (L C : ℝ) :
    ¬ AdmitsTreeProductEmbeddingWith 1 L C (ℝ × ℝ) := by
  rintro ⟨T, instT, -, htree, f, hf⟩; let _ := instT; have _ : IsRealTree (T 0) := htree 0
  exact not_isQuasiIsometricEmbedding_prod_real_of_isRealTree (L * 1) (1 * C + 0)
    (fun x ↦ f x 0) ((Isometry.of_dist_eq fun p q : ∀ j : Fin 1, T j ↦
      le_antisymm (dist_le_pi_dist p q 0) ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ by
        rw [Fin.eq_zero j])).isQuasiIsometricEmbedding.comp hf)

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ admits no rank-$1$ embedding. -/
theorem not_admitsTreeProductEmbedding_one_prod_real : ¬ AdmitsTreeProductEmbedding 1 (ℝ × ℝ) :=
  fun ⟨L, C, h⟩ ↦ not_admitsTreeProductEmbeddingWith_one_prod_real L C h

section ZeroRankSharpness

universe u

/-- No unbounded pseudometric space admits a rank-$0$ metric-tree-product embedding. -/
theorem not_admitsTreeProductEmbedding_zero_of_unbounded {X : Type u} [PseudoMetricSpace X]
    (hunb : ∀ R : ℝ, ∃ x y : X, R < dist x y) : ¬ AdmitsTreeProductEmbedding.{u} 0 X := by
  rintro ⟨L, C, T, instT, -, -, f, hf⟩
  let _ := instT
  obtain ⟨x, y, hxy⟩ := hunb (L * C)
  have h0 : dist (f x) (f y) = 0 := by
    rw [show f x = f y from funext fun j ↦ j.elim0, dist_self]
  have hlo := hf.le_dist x y
  rw [h0] at hlo
  have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist x y ≤ C by linarith) hf.pos.le
  rw [mul_inv_cancel_left₀ hf.pos.ne'] at hmul
  linarith

/-- The real line $\mathbb{R}$ admits no rank-$0$ metric-tree-product embedding. -/
theorem not_admitsTreeProductEmbedding_zero_real : ¬ AdmitsTreeProductEmbedding 0 ℝ :=
  not_admitsTreeProductEmbedding_zero_of_unbounded fun R ↦
    ⟨0, max R 0 + 1, by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      linarith [le_max_left R 0]⟩

end ZeroRankSharpness

section StarTree

universe u

/-- Canonical branching metric star tree with spokes indexed by `ι : Type u`, each of unit length
`(0, 1]`, glued at a common root `none`. Lives in `Type u` with no universe lift. -/
@[expose] def StarTree (ι : Type u) : Type u := Option (ι × Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `Metric.StarTree`. -/
theorem starTree_def (ι : Type u) : StarTree ι = Option (ι × Set.Ioc (0 : ℝ) 1) := rfl

namespace StarTree

/-- The central branch point (root) of `Metric.StarTree ι`. -/
@[expose] def center {ι : Type u} : StarTree ι := none

/-- The point at radial distance `r.1 ∈ (0, 1]` along spoke `i` of `Metric.StarTree ι`. -/
@[expose] def spoke {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) : StarTree ι := some (i, r)

/-- Definitional unfolding of `Metric.StarTree.center`. -/
theorem center_def {ι : Type u} : (center : StarTree ι) = none := rfl

/-- Definitional unfolding of `Metric.StarTree.spoke`. -/
theorem spoke_def {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    spoke i r = some (i, r) := rfl

/-- Every point of `Metric.StarTree ι` is either `center` or `spoke i r`. -/
theorem eq_center_or_spoke {ι : Type u} (x : StarTree ι) :
    x = center ∨ ∃ (i : ι) (r : Set.Ioc (0 : ℝ) 1), x = spoke i r := by
  cases x with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2, rfl⟩

/-- The center of `Metric.StarTree ι` is distinct from every spoke point. -/
@[simp]
theorem center_ne_spoke {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    (center : StarTree ι) ≠ spoke i r := by
  intro h; cases h

/-- Every spoke point of `Metric.StarTree ι` is distinct from the center. -/
@[simp]
theorem spoke_ne_center {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    spoke i r ≠ (center : StarTree ι) := by
  intro h; cases h

/-- Spoke points of `Metric.StarTree ι` are equal if and only if their spoke indices and radii
agree. -/
@[simp]
theorem spoke_inj {ι : Type u} {i j : ι} {r s : Set.Ioc (0 : ℝ) 1} :
    spoke i r = spoke j s ↔ i = j ∧ r = s := by
  constructor
  · intro h
    have hp : (i, r) = (j, s) := Option.some.inj h
    exact Prod.mk.inj hp
  · rintro ⟨rfl, rfl⟩; rfl

end StarTree

/-- Every star tree `Metric.StarTree ι` is nonempty (inhabited by its center). -/
instance instNonemptyStarTree (ι : Type u) : Nonempty (StarTree ι) := ⟨StarTree.center⟩

/-- Path-metric `MetricSpace` structure on `Metric.StarTree ι`: points on the same spoke lie at
distance $|r - s|$, while points on distinct spokes meet through the center at distance $r + s$. -/
noncomputable instance instMetricSpaceStarTree (ι : Type u) : MetricSpace (StarTree ι) where
  dist
    | none, none => 0
    | none, some (_, r) => r.val
    | some (_, r), none => r.val
    | some (i, r), some (j, s) =>
      @ite _ (i = j) (Classical.propDecidable _) |r.val - s.val| (r.val + s.val)
  dist_self x := by
    cases x with
    | none => rfl
    | some p => simp
  dist_comm x y := by
    rcases x with _ | ⟨i, r⟩ <;> rcases y with _ | ⟨j, s⟩
    · rfl
    · rfl
    · rfl
    · dsimp only
      by_cases hij : i = j
      · subst hij; simp [abs_sub_comm]
      · simp [hij, Ne.symm hij, add_comm]
  dist_triangle x y z := by
    rcases x with _ | ⟨i, r⟩ <;> rcases y with _ | ⟨j, s⟩ <;> rcases z with _ | ⟨k, t⟩
    · simp
    · simp
    · dsimp only; linarith [s.property.1]
    · dsimp only
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte]; linarith [neg_le_abs (s.val - t.val)]
      · simp only [hjk, ↓reduceIte]; linarith [s.property.1]
    · simp
    · dsimp only
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith [r.property.1, t.property.1], by linarith [r.property.1,
            t.property.1]⟩
      · simp only [hik, ↓reduceIte]; exact le_rfl
    · dsimp only
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; linarith [le_abs_self (r.val - s.val)]
      · simp only [hij, ↓reduceIte]; linarith [s.property.1]
    · dsimp only
      by_cases hij : i = j <;> by_cases hjk : j = k
      · subst hij; subst hjk; simp only [↓reduceIte]; exact abs_sub_le r.val s.val t.val
      · subst hij; simp only [hjk, ↓reduceIte]; linarith [le_abs_self (r.val - s.val)]
      · subst hjk; simp only [hij, ↓reduceIte]; linarith [neg_le_abs (s.val - t.val)]
      · by_cases hik : i = k
        · subst hik
          simp only [hij, hjk, ↓reduceIte]
          have habs : |r.val - t.val| ≤ r.val + t.val :=
            abs_le.mpr ⟨by linarith [r.property.1, t.property.1], by linarith [r.property.1,
                t.property.1]⟩
          linarith [s.property.1]
        · simp only [hik, hij, hjk, ↓reduceIte]; linarith [s.property.1]
  eq_of_dist_eq_zero {x y} h := by
    rcases x with _ | ⟨i, r⟩ <;> rcases y with _ | ⟨j, s⟩
    · rfl
    · dsimp only at h; linarith [s.property.1]
    · dsimp only at h; linarith [r.property.1]
    · dsimp only at h
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at h
        have hrs : r = s := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h))
        rw [hrs]
      · simp only [hij, ↓reduceIte] at h; linarith [r.property.1, s.property.1]

namespace StarTree

/-- Distance from `center` to `spoke i r` in `Metric.StarTree ι` equals `r.1`. -/
@[simp]
theorem dist_center_spoke {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    dist (center : StarTree ι) (spoke i r) = r.val := rfl

/-- Distance from `spoke i r` to `center` in `Metric.StarTree ι` equals `r.1`. -/
@[simp]
theorem dist_spoke_center {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    dist (spoke i r) (center : StarTree ι) = r.val := rfl

/-- Distance between two points on the same spoke of `Metric.StarTree ι` equals `|r.1 - s.1|`. -/
@[simp]
theorem dist_spoke_spoke_same {ι : Type u} (i : ι) (r s : Set.Ioc (0 : ℝ) 1) :
    dist (spoke i r) (spoke i s) = |r.val - s.val| := by
  change (@ite _ (i = i) (Classical.propDecidable _) |r.val - s.val| (r.val +
      s.val)) = |r.val - s.val|
  simp

/-- Distance between two points on distinct spokes of `Metric.StarTree ι` equals `r.1 + s.1`. -/
@[simp]
theorem dist_spoke_spoke_ne {ι : Type u} {i j : ι} (hij : i ≠ j)
    (r s : Set.Ioc (0 : ℝ) 1) :
    dist (spoke i r) (spoke j s) = r.val + s.val := by
  change (@ite _ (i = j) (Classical.propDecidable _) |r.val - s.val| (r.val + s.val)) =
      r.val + s.val
  simp [hij]

end StarTree

private noncomputable def starRay {ι : Type u} (i : ι) (t : ℝ) : StarTree ι :=
  if h : 0 < t then StarTree.spoke i ⟨min t 1, lt_min h zero_lt_one, min_le_right t 1⟩
  else StarTree.center

private lemma starRay_zero {ι : Type u} (i : ι) : starRay i 0 = StarTree.center := by
  simp [starRay]

private lemma starRay_val {ι : Type u} (i : ι) (r : Set.Ioc (0 : ℝ) 1) :
    starRay i r.val = StarTree.spoke i r := by
  simp only [starRay, r.property.1, ↓reduceDIte, StarTree.spoke_inj, true_and]
  exact Subtype.ext (min_eq_left r.property.2)

private lemma dist_starRay {ι : Type u} (i : ι) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    dist (starRay i a) (starRay i b) = |a - b| := by
  by_cases h1 : 0 < a <;> by_cases h2 : 0 < b
  · simp only [starRay, h1, h2, ↓reduceDIte, StarTree.dist_spoke_spoke_same]
    rw [min_eq_left ha.2, min_eq_left hb.2]
  · have hb0 : b = 0 := le_antisymm (not_lt.mp h2) hb.1
    simp only [starRay, h1, h2, ↓reduceDIte, StarTree.dist_spoke_center]
    rw [min_eq_left ha.2, hb0, sub_zero, abs_of_pos h1]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp h1) ha.1
    simp only [starRay, h1, h2, ↓reduceDIte, StarTree.dist_center_spoke]
    rw [min_eq_left hb.2, ha0, zero_sub, abs_neg, abs_of_pos h2]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp h1) ha.1
    have hb0 : b = 0 := le_antisymm (not_lt.mp h2) hb.1
    simp [starRay, ha0, hb0]

private noncomputable def starBiRay {ι : Type u} (i j : ι) (t : ℝ) : StarTree ι :=
  if 0 ≤ t then starRay j t else starRay i (-t)

private lemma dist_starBiRay_nonneg_neg {ι : Type u} {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : b < 0) (hb1 : -1 ≤ b) :
    dist (starBiRay i j a) (starBiRay i j b) = |a - b| := by
  have hbpos : 0 < -b := by linarith
  have hbn : ¬ (0 : ℝ) ≤ b := not_le.mpr hb0
  have hbmin : min (-b) 1 = -b := min_eq_left (by linarith)
  by_cases ha_pos : 0 < a
  · simp only [starBiRay, ha0, hbn, ↓reduceIte, starRay, ha_pos, hbpos, ↓reduceDIte,
      StarTree.dist_spoke_spoke_ne hij.symm]
    rw [min_eq_left ha1, hbmin, abs_of_nonneg (by linarith)]
    ring
  · have haeq : a = 0 := le_antisymm (not_lt.mp ha_pos) ha0
    simp only [starBiRay, ha0, hbn, ↓reduceIte, starRay, ha_pos, hbpos, ↓reduceDIte,
      StarTree.dist_center_spoke]
    rw [hbmin, haeq, zero_sub, abs_neg, abs_of_neg hb0]

private lemma dist_starBiRay {ι : Type u} {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    dist (starBiRay i j a) (starBiRay i j b) = |a - b| := by
  by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
  · simp only [starBiRay, ha0, hb0, ↓reduceIte]
    exact dist_starRay j ⟨ha0, ha.2⟩ ⟨hb0, hb.2⟩
  · exact dist_starBiRay_nonneg_neg hij ha0 ha.2 (lt_of_not_ge hb0) hb.1
  · rw [dist_comm, abs_sub_comm]
    exact dist_starBiRay_nonneg_neg hij hb0 hb.2 (lt_of_not_ge ha0) ha.1
  · simp only [starBiRay, ha0, hb0, ↓reduceIte]
    rw [dist_starRay i ⟨by linarith, by linarith [ha.1]⟩ ⟨by linarith, by linarith [hb.1]⟩]
    rw [show -a - -b = -(a - b) by ring, abs_neg]

private lemma isGeodesicSegment_of_isometryOn_Icc {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → X} {lo hi a b : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (hφ : ∀ u ∈ Set.Icc lo hi, ∀ v ∈ Set.Icc lo hi, dist (φ u) (φ v) = |u - v|) :
    TauCeti.IsGeodesicSegment (fun t ↦ φ ((1 - t) * a + t * b)) (φ a) (φ b) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) * a + r * b ∈ Set.Icc lo hi := fun r hr ↦
      ⟨by nlinarith [ha.1, hb.1, hr.1, hr.2], by nlinarith [ha.2, hb.2, hr.1, hr.2]⟩
    rw [hφ _ (hmem s hs) _ (hmem t ht), hφ a ha b hb,
      show ((1 - s) * a + s * b) - ((1 - t) * a + t * b) = (s - t) * (b - a) by ring,
      abs_mul, abs_sub_comm b a]

/-- Every star tree `Metric.StarTree ι` is a geodesic metric space. -/
instance instIsGeodesicSpaceStarTree (ι : Type u) : TauCeti.IsGeodesicSpace (StarTree ι) where
  exists_isGeodesicSegment x y := by
    classical
    rcases StarTree.eq_center_or_spoke x with rfl | ⟨i, r, rfl⟩ <;>
      rcases StarTree.eq_center_or_spoke y with rfl | ⟨j, s, rfl⟩
    · exact ⟨fun _ ↦ StarTree.center, TauCeti.isGeodesicSegment_const _⟩
    · refine ⟨fun t ↦ starRay j ((1 - t) * 0 + t * s.val), ?_⟩
      simpa only [starRay_zero, starRay_val] using
        isGeodesicSegment_of_isometryOn_Icc (φ := starRay j) (lo := 0) (hi := 1)
          (a := 0) (b := s.val) ⟨le_rfl, zero_le_one⟩ ⟨s.property.1.le, s.property.2⟩
          fun _ hu _ hv ↦ dist_starRay j hu hv
    · refine ⟨fun t ↦ starRay i ((1 - t) * r.val + t * 0), ?_⟩
      simpa only [starRay_zero, starRay_val] using
        isGeodesicSegment_of_isometryOn_Icc (φ := starRay i) (lo := 0) (hi := 1)
          (a := r.val) (b := 0) ⟨r.property.1.le, r.property.2⟩ ⟨le_rfl, zero_le_one⟩
          fun _ hu _ hv ↦ dist_starRay i hu hv
    · by_cases hij : i = j
      · subst hij
        refine ⟨fun t ↦ starRay i ((1 - t) * r.val + t * s.val), ?_⟩
        simpa only [starRay_val] using
          isGeodesicSegment_of_isometryOn_Icc (φ := starRay i) (lo := 0) (hi := 1)
            (a := r.val) (b :=
                s.val) ⟨r.property.1.le, r.property.2⟩ ⟨s.property.1.le, s.property.2⟩
            fun _ hu _ hv ↦ dist_starRay i hu hv
      · refine ⟨fun t ↦ starBiRay i j ((1 - t) * (-r.val) + t * s.val), ?_⟩
        have hnr : ¬ (0 : ℝ) ≤ -r.val := by linarith [r.property.1]
        have ha : starBiRay i j (-r.val) = StarTree.spoke i r := by
          simp only [starBiRay, hnr, ↓reduceIte, neg_neg, starRay_val]
        have hb : starBiRay i j s.val = StarTree.spoke j s := by
          simp only [starBiRay, s.property.1.le, ↓reduceIte, starRay_val]
        simpa only [ha, hb] using
          isGeodesicSegment_of_isometryOn_Icc (φ := starBiRay i j) (lo := -1) (hi := 1)
            (a := -r.val) (b := s.val) ⟨by linarith [r.property.2], by linarith [r.property.1]⟩
            ⟨by linarith [s.property.1], s.property.2⟩ fun _ hu _ hv ↦ dist_starBiRay hij hu hv

private lemma gromovProduct_starTree_center_spoke_spoke {ι : Type u} (i j : ι)
    (r s : Set.Ioc (0 : ℝ) 1) :
    gromovProduct (StarTree.center : StarTree ι) (StarTree.spoke i r) (StarTree.spoke j s) =
      @ite _ (i = j) (Classical.propDecidable _) (min r.val s.val) 0 := by
  rw [gromovProduct_eq, StarTree.dist_center_spoke, StarTree.dist_center_spoke]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, StarTree.dist_spoke_spoke_same]
    rcases le_total r.val s.val with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  · simp only [hij, ↓reduceIte, StarTree.dist_spoke_spoke_ne hij]; ring

/-- Every star tree `Metric.StarTree ι` is a metric tree ($\mathbb{R}$-tree). -/
instance instIsRealTreeStarTree (ι : Type u) : IsRealTree (StarTree ι) where
  toIsGeodesicSpace := instIsGeodesicSpaceStarTree ι
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl (StarTree.center : StarTree ι) fun x y z ↦ by
        rw [sub_zero]
        rcases StarTree.eq_center_or_spoke x with rfl | ⟨i, r, rfl⟩
        · exact (min_le_left _ _).trans
            (by rw [gromovProduct_self_left]; exact gromovProduct_nonneg _ _ _)
        rcases StarTree.eq_center_or_spoke y with rfl | ⟨j, s, rfl⟩
        · exact (min_le_left _ _).trans
            (by rw [gromovProduct_self_right]; exact gromovProduct_nonneg _ _ _)
        rcases StarTree.eq_center_or_spoke z with rfl | ⟨k, t, rfl⟩
        · exact (min_le_right _ _).trans
            (by rw [gromovProduct_self_right]; exact gromovProduct_nonneg _ _ _)
        rw [gromovProduct_starTree_center_spoke_spoke, gromovProduct_starTree_center_spoke_spoke,
          gromovProduct_starTree_center_spoke_spoke]
        by_cases hij : i = j <;> by_cases hjk : j = k
        · subst hij; subst hjk
          simp only [↓reduceIte]
          exact le_min ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_right _ _))
        · subst hij
          simp only [hjk, ↓reduceIte]; exact min_le_right _ _
        · subst hjk
          simp only [hij, ↓reduceIte]; exact min_le_left _ _
        · by_cases hik : i = k
          · subst hik
            simp only [hij, hjk, ↓reduceIte]
            exact (min_le_left _ _).trans (le_min r.property.1.le t.property.1.le)
          · simp only [hij, hjk, hik, ↓reduceIte]; exact min_le_left _ _

end StarTree

end Metric

namespace SimpleGraph

/-- **Bell–Fujiwara–Buyalo tree-product embedding theorem**: for every countable vertex type
`V : Type u` and every simple graph `G : SimpleGraph V` admitting a Bowditch tight-geodesic
family, `(V, G.dist)` quasi-isometrically embeds into a positive-rank finite $\ell^\infty$
product of nonempty metric trees. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbedding.{u}
    {V : Type u} [Countable V] {G : SimpleGraph V} (hG : G.HasTightGeodesics) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m V hG.connected.metricSpace.toPseudoMetricSpace := by
  rcases ‹Countable V› with ⟨_⟩
  obtain ⟨m, L, C, T, instT, hm, hne, hgeo, hhyp, f, hf⟩ := hG.exists_treeProductData
  exact ⟨m, hm, L, C, T, instT, hne,
    fun j ↦ @Metric.IsRealTree.mk (T j) (instT j) (hgeo j) (hhyp j), f, hf⟩

/-- Quantitative form of `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding`:
every countable tight-geodesic graph admits a positive-rank $(L, C)$-quasi-isometric
metric-tree-product embedding with $1 \le L$ and $0 \le C$. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbeddingWith.{u}
    {V : Type u} [Countable V] {G : SimpleGraph V} (hG : G.HasTightGeodesics) :
    ∃ (m : ℕ) (L C : ℝ), 0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
      @Metric.AdmitsTreeProductEmbeddingWith.{u} m L C V
        hG.connected.metricSpace.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace V := hG.connected.metricSpace.toPseudoMetricSpace
  obtain ⟨m, hm, L, C, h⟩ := hG.exists_admitsTreeProductEmbedding
  exact ⟨m, L, C, hm, h.one_le, h.nonneg, h⟩

/-- Uniform finite-family tree-product embedding for finitely many countable tight-geodesic
graphs: there exist a single positive rank `l` and uniform distortion constants `(L, C)` with
`1 ≤ L` and `0 ≤ C` working simultaneously for every graph in the family. -/
theorem exists_uniform_treeProduct_of_finite_hasTightGeodesics.{u, v}
    {ι : Type v} [Finite ι] {V : ι → Type u} [∀ i, Countable (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).HasTightGeodesics) :
    ∃ (l : ℕ) (L C : ℝ), 0 < l ∧ 1 ≤ L ∧ 0 ≤ C ∧
      ∀ i, @Metric.AdmitsTreeProductEmbeddingWith.{u} l L C (V i)
        (hG i).connected.metricSpace.toPseudoMetricSpace := by
  let _ : ∀ i, PseudoMetricSpace (V i) := fun i ↦ (hG i).connected.metricSpace.toPseudoMetricSpace
  exact Metric.exists_uniform_treeProduct_of_finite fun i ↦
    (hG i).exists_admitsTreeProductEmbedding

/-- Quasi-isometric pullback of `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding`:
any pseudometric space `P` in `Type u` that quasi-isometrically embeds into a countable
tight-geodesic graph admits a positive-rank metric-tree-product embedding. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbedding_of_isQuasiIsometricEmbedding.{u}
    {P V : Type u} [PseudoMetricSpace P] [Countable V] {G : SimpleGraph V}
    (hG : G.HasTightGeodesics) {L₀ C₀ : ℝ} {g : P → V}
    (hg : @Metric.IsQuasiIsometricEmbedding P V inferInstance
      hG.connected.metricSpace.toPseudoMetricSpace L₀ C₀ g) :
    ∃ m : ℕ, 0 < m ∧ Metric.AdmitsTreeProductEmbedding.{u} m P := by
  obtain ⟨m, hm, hV⟩ := hG.exists_admitsTreeProductEmbedding
  exact ⟨m, hm,
    @Metric.AdmitsTreeProductEmbedding.comp_isQuasiIsometricEmbedding.{u} m L₀ C₀ P V _
      hG.connected.metricSpace.toPseudoMetricSpace hV g hg⟩

/-- Unconditional rank-$1$ $(1, 0)$-isometric metric-tree embedding of `addCayley {(1 : ℤ)}` into
`ℝ`. -/
theorem admitsTreeProductEmbeddingWith_addCayley_int_singleton_one :
    @Metric.AdmitsTreeProductEmbeddingWith.{0} 1 1 0 ℤ
      isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace := by
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ ⟨0⟩, fun _ ↦ Real.instIsRealTree,
    fun n _ ↦ (n : ℝ), le_rfl, le_rfl, fun a b ↦ ?_⟩
  have hpi : _root_.Dist.dist (fun _ : Fin 1 ↦ (a : ℝ)) (fun _ : Fin 1 ↦ (b : ℝ)) =
      _root_.Dist.dist (a : ℝ) (b : ℝ) :=
    le_antisymm ((dist_pi_le_iff _root_.dist_nonneg).mpr fun _ ↦ le_rfl)
      (dist_le_pi_dist (fun _ : Fin 1 ↦ (a : ℝ)) (fun _ : Fin 1 ↦ (b : ℝ)) 0)
  have hd : _root_.Dist.dist (a : ℝ) (b : ℝ) = ((a - b).natAbs : ℝ) := by
    rw [Real.dist_eq, ← Int.cast_sub]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (a - b) <;> simp [hk]
  rw [hpi, hd, Connected.metricSpace_dist_eq, addCayley_int_singleton_one_dist]
  constructor <;> linarith

/-- Adjacent vertices in `SimpleGraph.starGraph r` have graph distance `1`. -/
theorem starGraph_dist_eq_one_of_adj {V : Type*} {r u v : V} (h : (starGraph r).Adj u v) :
    (starGraph r).dist u v = 1 :=
  dist_eq_one_iff_adj.mpr h

/-- Distinct non-center vertices in `SimpleGraph.starGraph r` have graph distance `2`. -/
theorem starGraph_dist_eq_two_of_ne_center {V : Type*} {r u v : V}
    (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v) : (starGraph r).dist u v = 2 := by
  have hle : (starGraph r).dist u v ≤ 2 :=
    dist_le (Walk.cons (starGraph_center_adj' hu.symm)
      (Walk.cons (starGraph_center_adj hv.symm) Walk.nil))
  have hpos : 0 < (starGraph r).dist u v := (connected_starGraph r).pos_dist_of_ne huv
  have hne1 : (starGraph r).dist u v ≠ 1 := fun h1 ↦ by
    rcases (starGraph_adj.mp (dist_eq_one_iff_adj.mp h1)).2 with rfl | rfl
    · exact hu rfl
    · exact hv rfl
  omega

/-- Every star graph `SimpleGraph.starGraph r` admits a Bowditch tight-geodesic family. -/
theorem hasTightGeodesics_starGraph {V : Type*} (r : V) : (starGraph r).HasTightGeodesics :=
  (isTree_starGraph r).hasTightGeodesics

/-- Unconditional rank-$1$ $(1, 0)$-isometric metric-tree embedding of any star graph
`SimpleGraph.starGraph r` (including arbitrary infinite-valence stars) into `Metric.StarTree V`. -/
theorem admitsTreeProductEmbeddingWith_starGraph.{u} {V : Type u} (r : V) :
    @Metric.AdmitsTreeProductEmbeddingWith.{u} 1 1 0 V
      (connected_starGraph r).metricSpace.toPseudoMetricSpace := by
  classical
  let f : V → Fin 1 → Metric.StarTree V := fun v _ ↦
    if v = r then Metric.StarTree.center
    else Metric.StarTree.spoke v ⟨1, zero_lt_one, le_rfl⟩
  let _ : PseudoMetricSpace V := (connected_starGraph r).metricSpace.toPseudoMetricSpace
  refine Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 1 ↦ Metric.StarTree V) (f := f)
    (Isometry.of_dist_eq (f := f) fun u v ↦ ?_).isQuasiIsometricEmbedding
  have hpi : _root_.Dist.dist (f u) (f v) = _root_.Dist.dist (f u 0) (f v 0) :=
    le_antisymm ((dist_pi_le_iff _root_.dist_nonneg).mpr fun j ↦ by rw [Fin.eq_zero j])
      (dist_le_pi_dist (f u) (f v) 0)
  rw [hpi, Connected.metricSpace_dist_eq]
  by_cases huv : u = v
  · subst huv; simp
  by_cases hur : u = r
  · subst hur
    have hvr : v ≠ u := Ne.symm huv
    simp only [f, ↓reduceIte, hvr, Metric.StarTree.dist_center_spoke,
      starGraph_dist_eq_one_of_adj (starGraph_center_adj huv), Nat.cast_one]
  by_cases hvr : v = r
  · subst hvr
    simp only [f, hur, ↓reduceIte, Metric.StarTree.dist_spoke_center,
      starGraph_dist_eq_one_of_adj (starGraph_center_adj' (Ne.symm hur)), Nat.cast_one]
  simp only [f, hur, hvr, ↓reduceIte, Metric.StarTree.dist_spoke_spoke_ne huv,
    starGraph_dist_eq_two_of_ne_center hur hvr huv, Nat.cast_ofNat]
  norm_num

/-- Unconditional rank-$1$ $(1, 0)$-isometric metric-tree embedding of the locally infinite
countable star graph `SimpleGraph.starGraph (0 : ℕ)` into `Metric.StarTree ℕ`. -/
theorem admitsTreeProductEmbeddingWith_starGraph_nat :
    @Metric.AdmitsTreeProductEmbeddingWith.{0} 1 1 0 ℕ
      (connected_starGraph (0 : ℕ)).metricSpace.toPseudoMetricSpace :=
  admitsTreeProductEmbeddingWith_starGraph (0 : ℕ)

/-- Unconditional rank-$2$ $(2, 0)$-quasi-isometric metric-tree-product embedding of the planar
integer grid `addCayley {(1, 0), (0, 1)}` into `Fin 2 → ℝ`. -/
theorem admitsTreeProductEmbeddingWith_addCayley_int_prod :
    @Metric.AdmitsTreeProductEmbeddingWith.{0} 2 2 0 (ℤ × ℤ)
      connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace := by
  let f : ℤ × ℤ → Fin 2 → ℝ := fun p ↦ Fin.cases (p.1 : ℝ) (fun _ ↦ (p.2 : ℝ))
  let _ : PseudoMetricSpace (ℤ × ℤ) :=
    connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
  refine Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 2 ↦ ℝ) (f := f) ⟨by norm_num, le_rfl, fun p q ↦ ?_⟩
  have hpi : _root_.Dist.dist (f p) (f q) =
      max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)| := by
    have h0 : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ _root_.Dist.dist (f p) (f q) := by
      have := dist_le_pi_dist (f p) (f q) 0
      simpa only [f, Fin.cases_zero, Real.dist_eq] using this
    have h1 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ _root_.Dist.dist (f p) (f q) := by
      have := dist_le_pi_dist (f p) (f q) (Fin.succ 0)
      simpa only [f, Fin.cases_succ, Real.dist_eq] using this
    refine le_antisymm
      ((dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))).mpr <|
        Fin.cases (by simp [f, Real.dist_eq]) fun _ ↦ by simp [f, Real.dist_eq])
      (max_le h0 h1)
  have hnat : ∀ a b : ℤ, ((a - b).natAbs : ℝ) = |(a : ℝ) - (b : ℝ)| := fun a b ↦ by
    rw [← Int.cast_sub]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (a - b) <;> simp [hk]
  have hd : _root_.Dist.dist p q = |(p.1 : ℝ) - (q.1 : ℝ)| + |(p.2 : ℝ) - (q.2 : ℝ)| := by
    rw [Connected.metricSpace_dist_eq, addCayley_int_prod_dist, Nat.cast_add, hnat, hnat]
  rw [hpi, hd]
  have ha : 0 ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := abs_nonneg _
  have hb : 0 ≤ |(p.2 : ℝ) - (q.2 : ℝ)| := abs_nonneg _
  constructor
  · linarith [le_max_left |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)|,
      le_max_right |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)|]
  · linarith [max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)]

/-- Sharpness of `0 < m` in `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding`:
the integer line `addCayley {(1 : ℤ)}` admits no rank-$0$ metric-tree-product embedding. -/
theorem not_admitsTreeProductEmbedding_zero_addCayley_int_singleton_one :
    ¬ @Metric.AdmitsTreeProductEmbedding.{0} 0 ℤ
      isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace ℤ :=
    isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
  refine Metric.not_admitsTreeProductEmbedding_zero_of_unbounded fun R ↦ ?_
  let n : ℕ := ⌈max R 0⌉₊ + 1
  refine ⟨0, (n : ℤ), ?_⟩
  rw [Connected.metricSpace_dist_eq, addCayley_int_singleton_one_dist, zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast]
  dsimp only [n]
  push_cast
  linarith [Nat.le_ceil (max R 0), le_max_left R 0]

/-- Sharpness of `HasTightGeodesics` / rank $1$: the connected fine planar integer grid
`addCayley {(1, 0), (0, 1)}` admits no rank-$1$ metric-tree-product embedding. -/
theorem not_admitsTreeProductEmbedding_one_addCayley_int_prod :
    ¬ @Metric.AdmitsTreeProductEmbedding.{0} 1 (ℤ × ℤ)
      connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace := by
  intro h
  let _ : PseudoMetricSpace (ℤ × ℤ) :=
    connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
  let g : ℝ × ℝ → ℤ × ℤ := fun p ↦ (⌊p.1⌋, ⌊p.2⌋)
  have hfloor : ∀ a b : ℝ, |a - b| - 1 ≤ ((⌊a⌋ - ⌊b⌋).natAbs : ℝ) ∧
      ((⌊a⌋ - ⌊b⌋).natAbs : ℝ) ≤ |a - b| + 1 := fun a b ↦ by
    have hcast : ((⌊a⌋ - ⌊b⌋).natAbs : ℝ) = |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| := by
      rw [← Int.cast_sub]
      obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (⌊a⌋ - ⌊b⌋) <;> simp [hk]
    rw [hcast]
    have ha1 := Int.floor_le a
    have ha2 := Int.lt_floor_add_one a
    have hb1 := Int.floor_le b
    have hb2 := Int.lt_floor_add_one b
    constructor
    · have hab : |a - b| ≤ |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| + 1 := abs_le.mpr
        ⟨by linarith [neg_le_abs ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))],
         by linarith [le_abs_self ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))]⟩
      linarith
    · exact abs_le.mpr
        ⟨by linarith [neg_le_abs (a - b)], by linarith [le_abs_self (a - b)]⟩
  have hg : Metric.IsQuasiIsometricEmbedding 2 2 g := by
    refine ⟨by norm_num, by norm_num, fun p q ↦ ?_⟩
    rw [Connected.metricSpace_dist_eq, addCayley_int_prod_dist, Nat.cast_add, Prod.dist_eq,
      Real.dist_eq, Real.dist_eq]
    obtain ⟨h1lo, h1hi⟩ := hfloor p.1 q.1
    obtain ⟨h2lo, h2hi⟩ := hfloor p.2 q.2
    have hmax_nonneg : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_of_le_left (abs_nonneg _)
    have h1nn : (0 : ℝ) ≤ ((⌊p.1⌋ - ⌊q.1⌋).natAbs : ℝ) := Nat.cast_nonneg _
    have h2nn : (0 : ℝ) ≤ ((⌊p.2⌋ - ⌊q.2⌋).natAbs : ℝ) := Nat.cast_nonneg _
    constructor
    · have hmax_le : max |p.1 - q.1| |p.2 - q.2| ≤
          ((⌊p.1⌋ - ⌊q.1⌋).natAbs : ℝ) + ((⌊p.2⌋ - ⌊q.2⌋).natAbs : ℝ) + 1 :=
        max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]
  exact Metric.not_admitsTreeProductEmbedding_one_prod_real (h.comp_isQuasiIsometricEmbedding hg)

end SimpleGraph
