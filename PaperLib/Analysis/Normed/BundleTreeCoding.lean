module

public import PaperLib.Combinatorics.SimpleGraph.BundleGraph
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Data.List.CommonPrefix

/-!
# Tree Coding and Weighted Branch Embeddings for Bundle Graphs

This module constructs the canonical countably branching tree coding of `SimpleGraph.BundleGraph`,
establishes tight metric estimates relating shortest-path distances to branch prefixes and weights,
and proves Swift's quantitative embedding theorem for bundle graphs into `(C₀, D₀)`-good
$\ell_\infty$-trees under standard Lean axioms.

1. **Tree depth, branch codes, and branch weights** (`namespace SimpleGraph.BundleGraph`):
   `treeDepth`, `branchCode`, `branchWeights`, length bounds
   `length_branchCode_le_treeDepth` and `length_branchWeights_eq`, and weight bounds
   `branchWeights_nonneg_and_le`.
2. **Common prefixes and metric estimates**: exact cross-branch and cross-series distance formulas
   and `branchCode_weights_metric_bounds` using `List.commonPrefixLength`.
3. **Good $\ell_\infty$-tree embedding**: `exists_biLipschitz_of_goodLinftyTree`, embedding any
   bundle graph `G` with `G.treeDepth ≤ N` into a normed space containing a `(C₀, D₀)`-good
   $\ell_\infty$-tree of height `N` with bi-Lipschitz distortion at most `6 * C₀ ^ 4 * D₀`.

## Main declarations

- `SimpleGraph.BundleGraph.treeDepth`, `SimpleGraph.BundleGraph.branchCode`,
  `SimpleGraph.BundleGraph.branchWeights`
- `SimpleGraph.BundleGraph.length_branchCode_le_treeDepth`,
  `SimpleGraph.BundleGraph.length_branchWeights_eq`,
  `SimpleGraph.BundleGraph.branchWeights_nonneg_and_le`,
  `SimpleGraph.BundleGraph.branchCode_weights_metric_bounds`
- `SimpleGraph.BundleGraph.exists_biLipschitz_of_goodLinftyTree`
-/

public section

open scoped ENNReal

universe u

namespace SimpleGraph.BundleGraph

/-! ### 1. Tree Depth, Branch Codes, and Branch Weights -/

/-- Recursive parallel nesting depth of a countably branching bundle graph `G`. -/
def treeDepth : BundleGraph → ℕ
  | edge => 0
  | series A B => max A.treeDepth B.treeDepth
  | parallel G₀ => G₀.treeDepth + 1

@[simp]
theorem treeDepth_edge : edge.treeDepth = 0 := by rfl

@[simp]
theorem treeDepth_series (A B : BundleGraph) :
    (series A B).treeDepth = max A.treeDepth B.treeDepth := by rfl

@[simp]
theorem treeDepth_parallel (G₀ : BundleGraph) :
    (parallel G₀).treeDepth = G₀.treeDepth + 1 := by rfl

private def mapHead (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: r => f a :: r

@[simp]
private lemma mapHead_nil (f : ℕ → ℕ) : mapHead f [] = [] := rfl

@[simp]
private lemma mapHead_cons (f : ℕ → ℕ) (a : ℕ) (r : List ℕ) :
    mapHead f (a :: r) = f a :: r := rfl

@[simp]
private lemma length_mapHead (f : ℕ → ℕ) (l : List ℕ) : (mapHead f l).length = l.length := by
  cases l <;> rfl

/-- Canonical branch address code in `List ℕ` for a vertex `u : G.Vert`. -/
def branchCode : (G : BundleGraph) → G.Vert → List ℕ
  | edge, _ => []
  | series _ _, .bot => []
  | series _ _, .top => []
  | series A _, .intern (.inl x) => mapHead (2 * ·) (branchCode A (.intern x))
  | series _ _, .intern (.inr (.inl ())) => []
  | series _ B, .intern (.inr (.inr y)) => mapHead (2 * · + 1) (branchCode B (.intern y))
  | parallel _, .bot => []
  | parallel _, .top => []
  | parallel G₀, .intern (k, x) => k :: branchCode G₀ (.intern x)

/-- Canonical sequence of pole-distance weights associated with `G.branchCode u`. -/
def branchWeights : (G : BundleGraph) → G.Vert → List ℝ
  | edge, _ => []
  | series _ _, .bot => []
  | series _ _, .top => []
  | series A _, .intern (.inl x) => branchWeights A (.intern x)
  | series _ _, .intern (.inr (.inl ())) => []
  | series _ B, .intern (.inr (.inr y)) => branchWeights B (.intern y)
  | parallel _, .bot => []
  | parallel _, .top => []
  | parallel G₀, .intern (_, x) =>
      ((min (G₀.level (.intern x)) (G₀.height - G₀.level (.intern x)) : ℕ) : ℝ) ::
        branchWeights G₀ (.intern x)

private lemma branchCode_bot (G : BundleGraph) : G.branchCode G.bot = [] := by
  rw [bot_eq]; cases G <;> rfl

private lemma branchCode_top (G : BundleGraph) : G.branchCode G.top = [] := by
  rw [top_eq]; cases G <;> rfl

private lemma branchWeights_bot (G : BundleGraph) : G.branchWeights G.bot = [] := by
  rw [bot_eq]; cases G <;> rfl

private lemma branchWeights_top (G : BundleGraph) : G.branchWeights G.top = [] := by
  rw [top_eq]; cases G <;> rfl

private lemma branchCode_seriesLeftHom (A B : BundleGraph) (x : A.Vert) :
    (series A B).branchCode (seriesLeftHom A B x) = mapHead (2 * ·) (A.branchCode x) := by
  cases x with
  | bot => rw [← bot_eq A, seriesLeftHom_bot, branchCode_bot, branchCode_bot]; rfl
  | top => rw [← top_eq A, seriesLeftHom_top, mid_eq, branchCode_top]; rfl
  | intern _ => rw [seriesLeftHom_intern]; rfl

private lemma branchCode_seriesRightHom (A B : BundleGraph) (y : B.Vert) :
    (series A B).branchCode (seriesRightHom A B y) = mapHead (2 * · + 1) (B.branchCode y) := by
  cases y with
  | bot => rw [← bot_eq B, seriesRightHom_bot, mid_eq, branchCode_bot]; rfl
  | top => rw [← top_eq B, seriesRightHom_top, branchCode_top, branchCode_top]; rfl
  | intern _ => rw [seriesRightHom_intern]; rfl

private lemma branchWeights_seriesLeftHom (A B : BundleGraph) (x : A.Vert) :
    (series A B).branchWeights (seriesLeftHom A B x) = A.branchWeights x := by
  cases x with
  | bot => rw [← bot_eq A, seriesLeftHom_bot, branchWeights_bot, branchWeights_bot]
  | top => rw [← top_eq A, seriesLeftHom_top, mid_eq, branchWeights_top]; rfl
  | intern _ => rw [seriesLeftHom_intern]; rfl

private lemma branchWeights_seriesRightHom (A B : BundleGraph) (y : B.Vert) :
    (series A B).branchWeights (seriesRightHom A B y) = B.branchWeights y := by
  cases y with
  | bot => rw [← bot_eq B, seriesRightHom_bot, mid_eq, branchWeights_bot]; rfl
  | top => rw [← top_eq B, seriesRightHom_top, branchWeights_top, branchWeights_top]
  | intern _ => rw [seriesRightHom_intern]; rfl

/-- The length of `G.branchCode u` is bounded above by `G.treeDepth`. -/
theorem length_branchCode_le_treeDepth (G : BundleGraph) (u : G.Vert) :
    (G.branchCode u).length ≤ G.treeDepth := by
  induction G with
  | edge => simp [branchCode]
  | series A B ihA ihB =>
      rcases u with _ | _ | (x | ⟨⟨⟩⟩ | y)
      · simp [branchCode]
      · simp [branchCode]
      · rw [branchCode, length_mapHead, treeDepth_series]
        exact le_trans (ihA (.intern x)) (le_max_left _ _)
      · simp [branchCode]
      · rw [branchCode, length_mapHead, treeDepth_series]
        exact le_trans (ihB (.intern y)) (le_max_right _ _)
  | parallel G₀ ih =>
      rcases u with _ | _ | ⟨k, x⟩
      · simp [branchCode]
      · simp [branchCode]
      · simp only [branchCode, List.length_cons, treeDepth_parallel]
        exact Nat.succ_le_succ (ih (.intern x))

/-- The weight list `G.branchWeights u` has the same length as `G.branchCode u`. -/
theorem length_branchWeights_eq (G : BundleGraph) (u : G.Vert) :
    (G.branchWeights u).length = (G.branchCode u).length := by
  induction G with
  | edge => rfl
  | series A B ihA ihB =>
      rcases u with _ | _ | (x | ⟨⟨⟩⟩ | y)
      · rfl
      · rfl
      · simpa [branchWeights, branchCode, length_mapHead] using ihA (.intern x)
      · rfl
      · simpa [branchWeights, branchCode, length_mapHead] using ihB (.intern y)
  | parallel G₀ ih =>
      rcases u with _ | _ | ⟨k, x⟩
      · rfl
      · rfl
      · simpa [branchWeights, branchCode] using ih (.intern x)

/-- Every weight in `G.branchWeights u` is nonnegative and bounded above by the minimum
distance from `u` to the two poles of `G`. -/
theorem branchWeights_nonneg_and_le (G : BundleGraph) (u : G.Vert) :
    ∀ w ∈ G.branchWeights u,
      0 ≤ w ∧ w ≤ ((min (G.level u) (G.height - G.level u) : ℕ) : ℝ) := by
  induction G with
  | edge => intro w hw; simp [branchWeights] at hw
  | series A B ihA ihB =>
      rcases u with _ | _ | (x | ⟨⟨⟩⟩ | y)
      · intro w hw; simp [branchWeights] at hw
      · intro w hw; simp [branchWeights] at hw
      · intro w hw
        obtain ⟨h0, hle⟩ := ihA (.intern x) w hw
        refine ⟨h0, hle.trans ?_⟩
        have hlev : (series A B).level (.intern (.inl x)) = A.level (.intern x) :=
          (congrArg (series A B).level (seriesLeftHom_intern A B x).symm).trans
            (level_seriesLeftHom A B (.intern x))
        rw [hlev, height_series]
        exact Nat.cast_le.mpr (le_min (min_le_left _ _)
          (le_trans (min_le_right _ _) (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)))
      · intro w hw; simp [branchWeights] at hw
      · intro w hw
        obtain ⟨h0, hle⟩ := ihB (.intern y) w hw
        refine ⟨h0, hle.trans ?_⟩
        have hlev : (series A B).level (.intern (.inr (.inr y))) =
            A.height + B.level (.intern y) :=
          (congrArg (series A B).level (seriesRightHom_intern A B y).symm).trans
            (level_seriesRightHom A B (.intern y))
        rw [hlev, height_series]
        have hsub : A.height + B.height - (A.height + B.level (.intern y)) =
            B.height - B.level (.intern y) := by omega
        rw [hsub]
        exact Nat.cast_le.mpr (le_min (le_trans (min_le_left _ _) (Nat.le_add_left _ _))
          (min_le_right _ _))
  | parallel G₀ ih =>
      rcases u with _ | _ | ⟨k, x⟩
      · intro w hw; simp [branchWeights] at hw
      · intro w hw; simp [branchWeights] at hw
      · intro w hw
        have hlev : (parallel G₀).level (.intern (k, x)) = G₀.level (.intern x) :=
          (congrArg (parallel G₀).level (parallelBranchHom_intern G₀ k x).symm).trans
            (level_parallelBranchHom G₀ k (.intern x))
        rw [hlev, height_parallel]
        simp only [branchWeights, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact ⟨Nat.cast_nonneg _, le_rfl⟩
        · exact ih (.intern x) w hw'

/-! ### 2. Common Prefixes and Metric Bounds -/

private lemma commonPrefixLength_mapHead_mul_two :
    ∀ l₁ l₂ : List ℕ,
      List.commonPrefixLength (mapHead (2 * ·) l₁) (mapHead (2 * ·) l₂) =
        List.commonPrefixLength l₁ l₂
  | [], _ => by simp [List.commonPrefixLength_nil_left]
  | _ :: _, [] => by simp [List.commonPrefixLength_nil_right]
  | a :: as, b :: bs => by
      simp only [mapHead_cons, List.commonPrefixLength_cons_cons]
      have h : (2 * a = 2 * b) ↔ (a = b) := by omega
      simp [h]

private lemma commonPrefixLength_mapHead_mul_two_add_one :
    ∀ l₁ l₂ : List ℕ,
      List.commonPrefixLength (mapHead (2 * · + 1) l₁) (mapHead (2 * · + 1) l₂) =
        List.commonPrefixLength l₁ l₂
  | [], _ => by simp [List.commonPrefixLength_nil_left]
  | _ :: _, [] => by simp [List.commonPrefixLength_nil_right]
  | a :: as, b :: bs => by
      simp only [mapHead_cons, List.commonPrefixLength_cons_cons]
      simp

private lemma commonPrefixLength_mapHead_even_odd :
    ∀ l₁ l₂ : List ℕ,
      List.commonPrefixLength (mapHead (2 * ·) l₁) (mapHead (2 * · + 1) l₂) = 0
  | [], _ => List.commonPrefixLength_nil_left _
  | _ :: _, [] => List.commonPrefixLength_nil_right _
  | a :: as, b :: bs => by
      have h : 2 * a ≠ 2 * b + 1 := by omega
      simp [mapHead_cons, List.commonPrefixLength_cons_cons, h]

private lemma abs_min_level_sub_le_dist (G : BundleGraph) (u v : G.Vert) :
    |((min (G.level u) (G.height - G.level u) : ℕ) : ℝ) -
        ((min (G.level v) (G.height - G.level v) : ℕ) : ℝ)| ≤ Dist.dist u v := by
  have hu := G.level_le_height u
  have hv := G.level_le_height v
  have h1 : |((min (G.level u) (G.height - G.level u) : ℕ) : ℝ) -
      ((min (G.level v) (G.height - G.level v) : ℕ) : ℝ)| ≤
      |(G.level u : ℝ) - (G.level v : ℝ)| := by
    rcases le_total (G.level u) (G.height - G.level u) with hu1 | hu1 <;>
      rcases le_total (G.level v) (G.height - G.level v) with hv1 | hv1 <;>
      simp only [min_eq_left, min_eq_right, hu1, hv1]
    · exact le_rfl
    · have hu' : (G.level u : ℝ) ≤ (G.height : ℝ) - (G.level u : ℝ) := by
        rw [← Nat.cast_sub hu]; exact Nat.cast_le.mpr hu1
      have hv' : (G.height : ℝ) - (G.level v : ℝ) ≤ (G.level v : ℝ) := by
        rw [← Nat.cast_sub hv]; exact Nat.cast_le.mpr hv1
      rw [Nat.cast_sub hv, abs_le]
      constructor <;> linarith [le_abs_self ((G.level u : ℝ) - (G.level v : ℝ)),
        neg_le_abs ((G.level u : ℝ) - (G.level v : ℝ))]
    · have hu' : (G.height : ℝ) - (G.level u : ℝ) ≤ (G.level u : ℝ) := by
        rw [← Nat.cast_sub hu]; exact Nat.cast_le.mpr hu1
      have hv' : (G.level v : ℝ) ≤ (G.height : ℝ) - (G.level v : ℝ) := by
        rw [← Nat.cast_sub hv]; exact Nat.cast_le.mpr hv1
      rw [Nat.cast_sub hu, abs_le]
      constructor <;> linarith [le_abs_self ((G.level u : ℝ) - (G.level v : ℝ)),
        neg_le_abs ((G.level u : ℝ) - (G.level v : ℝ))]
    · rw [Nat.cast_sub hu, Nat.cast_sub hv]
      have hsub : ((G.height : ℝ) - (G.level u : ℝ)) - ((G.height : ℝ) - (G.level v : ℝ)) =
          -((G.level u : ℝ) - (G.level v : ℝ)) := by ring
      rw [hsub, abs_neg]
  exact h1.trans (abs_level_sub_le_dist G u v)

private def MetricBoundsProp (G : BundleGraph) (u v : G.Vert) : Prop :=
  let m := List.commonPrefixLength (G.branchCode u) (G.branchCode v)
  (∀ i < m, |((G.branchWeights u).getD i 0) - ((G.branchWeights v).getD i 0)| ≤ Dist.dist u v) ∧
    (∀ i, m ≤ i → i < (G.branchWeights u).length →
      (G.branchWeights u).getD i 0 ≤ Dist.dist u v) ∧
    (∀ i, m ≤ i → i < (G.branchWeights v).length →
      (G.branchWeights v).getD i 0 ≤ Dist.dist u v) ∧
    (Dist.dist u v = |(G.level u : ℝ) - (G.level v : ℝ)| ∨
      (m < (G.branchCode u).length ∧ m < (G.branchCode v).length ∧
        Dist.dist u v ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)|
          ((G.branchWeights u).getD m 0) ∧
        Dist.dist u v ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)|
          ((G.branchWeights v).getD m 0)))

private lemma metric_bounds_bot_left (G : BundleGraph) (v : G.Vert) :
    MetricBoundsProp G G.bot v := by
  dsimp only [MetricBoundsProp]
  have hm : List.commonPrefixLength (G.branchCode G.bot) (G.branchCode v) = 0 := by
    rw [branchCode_bot, List.commonPrefixLength_nil_left]
  rw [hm]
  refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _),
    fun i _ hi ↦ by rw [branchWeights_bot] at hi; exact absurd hi (Nat.not_lt_zero _),
    fun i _ hi ↦ ?_, Or.inl ?_⟩
  · have hmem : (G.branchWeights v).getD i 0 ∈ G.branchWeights v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    rw [dist_bot_right]
    exact (branchWeights_nonneg_and_le G v _ hmem).2.trans (Nat.cast_le.mpr (min_le_left _ _))
  · rw [dist_bot_right, level_bot, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]

private lemma metric_bounds_top_left (G : BundleGraph) (v : G.Vert) :
    MetricBoundsProp G G.top v := by
  dsimp only [MetricBoundsProp]
  have hm : List.commonPrefixLength (G.branchCode G.top) (G.branchCode v) = 0 := by
    rw [branchCode_top, List.commonPrefixLength_nil_left]
  rw [hm]
  have hd : Dist.dist G.top v = (G.height : ℝ) - (G.level v : ℝ) := by
    rw [_root_.dist_comm, dist_eq, simpleGraph_dist_top_left, Nat.cast_sub (G.level_le_height v)]
  refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _),
    fun i _ hi ↦ by rw [branchWeights_top] at hi; exact absurd hi (Nat.not_lt_zero _),
    fun i _ hi ↦ ?_, Or.inl ?_⟩
  · have hmem : (G.branchWeights v).getD i 0 ∈ G.branchWeights v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    rw [hd, ← Nat.cast_sub (G.level_le_height v)]
    exact (branchWeights_nonneg_and_le G v _ hmem).2.trans (Nat.cast_le.mpr (min_le_right _ _))
  · have hv : (G.level v : ℝ) ≤ (G.height : ℝ) := Nat.cast_le.mpr (G.level_le_height v)
    rw [hd, level_top, abs_of_nonneg (sub_nonneg.mpr hv)]

private lemma metric_bounds_symm (G : BundleGraph) {u v : G.Vert} (h : MetricBoundsProp G v u) :
    MetricBoundsProp G u v := by
  dsimp only [MetricBoundsProp] at h ⊢
  rw [List.commonPrefixLength_comm (G.branchCode u) (G.branchCode v), _root_.dist_comm u v,
    abs_sub_comm (G.level u : ℝ) (G.level v : ℝ)]
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun i hi ↦ by rw [abs_sub_comm]; exact h1 i hi, h3, h2, ?_⟩
  rcases h4 with heq | ⟨hlv, hlu, hbu, hbv⟩
  · exact Or.inl heq
  · exact Or.inr ⟨hlu, hlv, hbv, hbu⟩

private lemma metric_bounds_series_lr (A B : BundleGraph) (x : A.Vert) (y : B.Vert) :
    MetricBoundsProp (series A B) (seriesLeftHom A B x) (seriesRightHom A B y) := by
  dsimp only [MetricBoundsProp]
  have hm : List.commonPrefixLength ((series A B).branchCode (seriesLeftHom A B x))
      ((series A B).branchCode (seriesRightHom A B y)) = 0 := by
    rw [branchCode_seriesLeftHom, branchCode_seriesRightHom, commonPrefixLength_mapHead_even_odd]
  have hd := dist_series_left_right A B x y
  have hsub : |((series A B).level (seriesLeftHom A B x) : ℝ) -
      ((series A B).level (seriesRightHom A B y) : ℝ)| =
      ((A.height - A.level x : ℕ) : ℝ) + (B.level y : ℝ) := by
    have hx := A.level_le_height x
    rw [level_seriesLeftHom, level_seriesRightHom, Nat.cast_add, Nat.cast_sub hx]
    have hnonpos : (A.level x : ℝ) - ((A.height : ℝ) + (B.level y : ℝ)) ≤ 0 := by
      have : (A.level x : ℝ) ≤ (A.height : ℝ) := Nat.cast_le.mpr hx
      have : (0 : ℝ) ≤ (B.level y : ℝ) := Nat.cast_nonneg _
      linarith
    rw [abs_of_nonpos hnonpos]
    ring
  rw [hm]
  refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ hi ↦ ?_, fun i _ hi ↦ ?_, Or.inl hd⟩
  · rw [branchWeights_seriesLeftHom] at hi ⊢
    have hmem : (A.branchWeights x).getD i 0 ∈ A.branchWeights x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hle' : ((min (A.level x) (A.height - A.level x) : ℕ) : ℝ) ≤
        ((A.height - A.level x : ℕ) : ℝ) + (B.level y : ℝ) := by
      have h1 : ((min (A.level x) (A.height - A.level x) : ℕ) : ℝ) ≤
          ((A.height - A.level x : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h2 : (0 : ℝ) ≤ (B.level y : ℝ) := Nat.cast_nonneg _
      linarith
    exact (branchWeights_nonneg_and_le A x _ hmem).2.trans (hle'.trans_eq (hsub.symm.trans hd.symm))
  · rw [branchWeights_seriesRightHom] at hi ⊢
    have hmem : (B.branchWeights y).getD i 0 ∈ B.branchWeights y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hle' : ((min (B.level y) (B.height - B.level y) : ℕ) : ℝ) ≤
        ((A.height - A.level x : ℕ) : ℝ) + (B.level y : ℝ) := by
      have h1 : ((min (B.level y) (B.height - B.level y) : ℕ) : ℝ) ≤ (B.level y : ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      have h2 : (0 : ℝ) ≤ ((A.height - A.level x : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact (branchWeights_nonneg_and_le B y _ hmem).2.trans (hle'.trans_eq (hsub.symm.trans hd.symm))

private lemma parallel_diff_branch_three_max (a b h : ℕ) (ha : a ≤ h) (hb : b ≤ h) :
    ((min (a + b) ((h - a) + (h - b)) : ℕ) : ℝ) ≤
      3 * max |(a : ℝ) - (b : ℝ)| ((min a (h - a) : ℕ) : ℝ) := by
  have h1 : ((min (a + b) ((h - a) + (h - b)) : ℕ) : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
    exact_mod_cast min_le_left _ _
  have h2 : ((min (a + b) ((h - a) + (h - b)) : ℕ) : ℝ) ≤
      ((h : ℝ) - (a : ℝ)) + ((h : ℝ) - (b : ℝ)) := by
    have : ((min (a + b) ((h - a) + (h - b)) : ℕ) : ℝ) ≤
        (((h - a) + (h - b) : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_sub hb] at this
    exact this
  set M := max |(a : ℝ) - (b : ℝ)| ((min a (h - a) : ℕ) : ℝ)
  have hM1 : |(a : ℝ) - (b : ℝ)| ≤ M := le_max_left _ _
  have hM2 : ((min a (h - a) : ℕ) : ℝ) ≤ M := le_max_right _ _
  have hMb : (b : ℝ) - (a : ℝ) ≤ M := by
    have := neg_le_abs ((a : ℝ) - (b : ℝ)); rw [neg_sub] at this; exact this.trans hM1
  have hMa : (a : ℝ) - (b : ℝ) ≤ M := (le_abs_self _).trans hM1
  rcases le_total a (h - a) with hle | hle
  · have hmin : ((min a (h - a) : ℕ) : ℝ) = (a : ℝ) := by rw [min_eq_left hle]
    rw [hmin] at hM2; linarith
  · have hmin : ((min a (h - a) : ℕ) : ℝ) = (h : ℝ) - (a : ℝ) := by
      rw [min_eq_right hle, Nat.cast_sub ha]
    rw [hmin] at hM2; linarith

private lemma metric_bounds_parallel_ne (G₀ : BundleGraph) (k₁ k₂ : ℕ) (hk : k₁ ≠ k₂)
    (x y : G₀.InternalVert) :
    MetricBoundsProp (parallel G₀) (parallelBranchHom G₀ k₁ (.intern x))
      (parallelBranchHom G₀ k₂ (.intern y)) := by
  dsimp only [MetricBoundsProp]
  let u : (parallel G₀).Vert := parallelBranchHom G₀ k₁ (.intern x)
  let v : (parallel G₀).Vert := parallelBranchHom G₀ k₂ (.intern y)
  have hu_code : (parallel G₀).branchCode u = k₁ :: G₀.branchCode (.intern x) := by
    dsimp [u]; rw [parallelBranchHom_intern]; rfl
  have hv_code : (parallel G₀).branchCode v = k₂ :: G₀.branchCode (.intern y) := by
    dsimp [v]; rw [parallelBranchHom_intern]; rfl
  have hm : List.commonPrefixLength ((parallel G₀).branchCode u)
      ((parallel G₀).branchCode v) = 0 := by
    rw [hu_code, hv_code, List.commonPrefixLength_cons_cons]; simp [hk]
  have hd := dist_parallel_intern_ne G₀ k₁ k₂ hk x y
  change Dist.dist u v = _ at hd
  have hx_le := G₀.level_le_height (.intern x)
  have hy_le := G₀.level_le_height (.intern y)
  have hu_lev : (parallel G₀).level u = G₀.level (.intern x) :=
    level_parallelBranchHom G₀ k₁ (.intern x)
  have hv_lev : (parallel G₀).level v = G₀.level (.intern y) :=
    level_parallelBranchHom G₀ k₂ (.intern y)
  have hu_w0 : ((parallel G₀).branchWeights u).getD 0 0 =
      ((min (G₀.level (.intern x)) (G₀.height - G₀.level (.intern x)) : ℕ) : ℝ) := by
    dsimp [u]; rw [parallelBranchHom_intern]; rfl
  have hv_w0 : ((parallel G₀).branchWeights v).getD 0 0 =
      ((min (G₀.level (.intern y)) (G₀.height - G₀.level (.intern y)) : ℕ) : ℝ) := by
    dsimp [v]; rw [parallelBranchHom_intern]; rfl
  change (∀ i < List.commonPrefixLength ((parallel G₀).branchCode u)
      ((parallel G₀).branchCode v), _) ∧ _
  rw [hm]
  refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ hi ↦ ?_, fun i _ hi ↦ ?_, Or.inr ?_⟩
  · have hmem : ((parallel G₀).branchWeights u).getD i 0 ∈ (parallel G₀).branchWeights u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hle := (branchWeights_nonneg_and_le (parallel G₀) u _ hmem).2
    rw [hu_lev, height_parallel] at hle
    have hle' : min (G₀.level (.intern x)) (G₀.height - G₀.level (.intern x)) ≤
        min (G₀.level (.intern x) + G₀.level (.intern y))
          ((G₀.height - G₀.level (.intern x)) + (G₀.height - G₀.level (.intern y))) :=
      le_min (le_trans (min_le_left _ _) (Nat.le_add_right _ _))
        (le_trans (min_le_right _ _) (Nat.le_add_right _ _))
    exact hle.trans ((Nat.cast_le.mpr hle').trans_eq hd.symm)
  · have hmem : ((parallel G₀).branchWeights v).getD i 0 ∈ (parallel G₀).branchWeights v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hle := (branchWeights_nonneg_and_le (parallel G₀) v _ hmem).2
    rw [hv_lev, height_parallel] at hle
    have hle' : min (G₀.level (.intern y)) (G₀.height - G₀.level (.intern y)) ≤
        min (G₀.level (.intern x) + G₀.level (.intern y))
          ((G₀.height - G₀.level (.intern x)) + (G₀.height - G₀.level (.intern y))) :=
      le_min (le_trans (min_le_left _ _) (Nat.le_add_left _ _))
        (le_trans (min_le_right _ _) (Nat.le_add_left _ _))
    exact hle.trans ((Nat.cast_le.mpr hle').trans_eq hd.symm)
  · refine ⟨by rw [hu_code, List.length_cons]; exact Nat.succ_pos _,
      by rw [hv_code, List.length_cons]; exact Nat.succ_pos _, ?_, ?_⟩
    · rw [hd, hu_lev, hv_lev, hu_w0]
      exact parallel_diff_branch_three_max _ _ _ hx_le hy_le
    · rw [hd, hu_lev, hv_lev, hv_w0, abs_sub_comm (G₀.level (.intern x) : ℝ),
        add_comm (G₀.level (.intern x)) (G₀.level (.intern y)),
        add_comm (G₀.height - G₀.level (.intern x)) (G₀.height - G₀.level (.intern y))]
      exact parallel_diff_branch_three_max _ _ _ hy_le hx_le

/-- Metric bounds relating shortest-path distance `Dist.dist u v` in `G` to the common prefix
length `m` and entries of `G.branchWeights u` and `G.branchWeights v`. -/
theorem branchCode_weights_metric_bounds (G : BundleGraph) (u v : G.Vert) :
    let m := List.commonPrefixLength (G.branchCode u) (G.branchCode v)
    (∀ i < m, |((G.branchWeights u).getD i 0) - ((G.branchWeights v).getD i 0)| ≤
        Dist.dist u v) ∧
      (∀ i, m ≤ i → i < (G.branchWeights u).length →
        (G.branchWeights u).getD i 0 ≤ Dist.dist u v) ∧
      (∀ i, m ≤ i → i < (G.branchWeights v).length →
        (G.branchWeights v).getD i 0 ≤ Dist.dist u v) ∧
      (Dist.dist u v = |(G.level u : ℝ) - (G.level v : ℝ)| ∨
        (m < (G.branchCode u).length ∧ m < (G.branchCode v).length ∧
          Dist.dist u v ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)|
            ((G.branchWeights u).getD m 0) ∧
          Dist.dist u v ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)|
            ((G.branchWeights v).getD m 0))) := by
  change MetricBoundsProp G u v
  induction G with
  | edge =>
      have hub : u = edge.bot ∨ u = edge.top := by
        rcases u with _ | _ | x
        · exact Or.inl (bot_eq edge).symm
        · exact Or.inr (top_eq edge).symm
        · exact Empty.elim x
      rcases hub with rfl | rfl
      · exact metric_bounds_bot_left edge v
      · exact metric_bounds_top_left edge v
  | series A B ihA ihB =>
      rcases series_vert_cases A B u with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
        rcases series_vert_cases A B v with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · have h := ihA x x'
        dsimp only [MetricBoundsProp] at h ⊢
        rw [branchCode_seriesLeftHom, branchCode_seriesLeftHom,
          commonPrefixLength_mapHead_mul_two, branchWeights_seriesLeftHom,
          branchWeights_seriesLeftHom, (isometry_seriesLeftHom A B).dist_eq,
          level_seriesLeftHom, level_seriesLeftHom]
        simpa only [length_mapHead] using h
      · exact metric_bounds_series_lr A B x y'
      · exact metric_bounds_symm (series A B) (metric_bounds_series_lr A B x' y)
      · have h := ihB y y'
        dsimp only [MetricBoundsProp] at h ⊢
        rw [branchCode_seriesRightHom, branchCode_seriesRightHom,
          commonPrefixLength_mapHead_mul_two_add_one, branchWeights_seriesRightHom,
          branchWeights_seriesRightHom, (isometry_seriesRightHom A B).dist_eq,
          level_seriesRightHom, level_seriesRightHom]
        have hlev : ((A.height + B.level y : ℕ) : ℝ) -
            ((A.height + B.level y' : ℕ) : ℝ) =
            (B.level y : ℝ) - (B.level y' : ℝ) := by
          push_cast; ring
        rw [hlev]
        simpa only [length_mapHead] using h
  | parallel G₀ ih =>
      rcases u with _ | _ | ⟨k₁, x⟩
      · simpa only [bot_eq] using metric_bounds_bot_left (parallel G₀) v
      · simpa only [top_eq] using metric_bounds_top_left (parallel G₀) v
      · rcases v with _ | _ | ⟨k₂, y⟩
        · simpa only [bot_eq] using metric_bounds_symm (parallel G₀)
            (metric_bounds_bot_left (parallel G₀) (.intern (k₁, x)))
        · simpa only [top_eq] using metric_bounds_symm (parallel G₀)
            (metric_bounds_top_left (parallel G₀) (.intern (k₁, x)))
        · by_cases hk : k₁ = k₂
          · subst hk
            let ux : G₀.Vert := .intern x
            let vy : G₀.Vert := .intern y
            have h := ih ux vy
            dsimp only [MetricBoundsProp] at h ⊢
            let hu_pt : (parallel G₀).Vert := .intern (k₁, x)
            let hv_pt : (parallel G₀).Vert := .intern (k₁, y)
            have hu : hu_pt = parallelBranchHom G₀ k₁ ux :=
              (parallelBranchHom_intern G₀ k₁ x).symm
            have hv : hv_pt = parallelBranchHom G₀ k₁ vy :=
              (parallelBranchHom_intern G₀ k₁ y).symm
            have hcode_u : (parallel G₀).branchCode hu_pt = k₁ :: G₀.branchCode ux := rfl
            have hcode_v : (parallel G₀).branchCode hv_pt = k₁ :: G₀.branchCode vy := rfl
            have hw_u : (parallel G₀).branchWeights hu_pt =
                ((min (G₀.level ux) (G₀.height - G₀.level ux) : ℕ) : ℝ) ::
                  G₀.branchWeights ux := rfl
            have hw_v : (parallel G₀).branchWeights hv_pt =
                ((min (G₀.level vy) (G₀.height - G₀.level vy) : ℕ) : ℝ) ::
                  G₀.branchWeights vy := rfl
            have hdist : Dist.dist hu_pt hv_pt = Dist.dist ux vy := by
              rw [hu, hv, (isometry_parallelBranchHom G₀ k₁).dist_eq]
            have hlev_u : (parallel G₀).level hu_pt = G₀.level ux := by
              rw [hu, level_parallelBranchHom]
            have hlev_v : (parallel G₀).level hv_pt = G₀.level vy := by
              rw [hv, level_parallelBranchHom]
            have hm_eq : List.commonPrefixLength ((parallel G₀).branchCode hu_pt)
                ((parallel G₀).branchCode hv_pt) =
                List.commonPrefixLength (G₀.branchCode ux) (G₀.branchCode vy) + 1 := by
              rw [hcode_u, hcode_v, List.commonPrefixLength_cons_cons]; simp
            change (∀ i < List.commonPrefixLength ((parallel G₀).branchCode hu_pt)
                ((parallel G₀).branchCode hv_pt), _) ∧ _
            rw [hm_eq, hdist, hlev_u, hlev_v]
            rcases h with ⟨h1, h2, h3, h4⟩
            refine ⟨fun i hi ↦ ?_, fun i hi hlen ↦ ?_, fun i hi hlen ↦ ?_, ?_⟩
            · cases i with
              | zero =>
                  rw [hw_u, hw_v]
                  simpa using abs_min_level_sub_le_dist G₀ ux vy
              | succ j => rw [hw_u, hw_v]; exact h1 j (Nat.lt_of_succ_lt_succ hi)
            · cases i with
              | zero => omega
              | succ j =>
                  rw [hw_u] at hlen ⊢
                  exact h2 j (Nat.le_of_succ_le_succ hi) (Nat.lt_of_succ_lt_succ hlen)
            · cases i with
              | zero => omega
              | succ j =>
                  rw [hw_v] at hlen ⊢
                  exact h3 j (Nat.le_of_succ_le_succ hi) (Nat.lt_of_succ_lt_succ hlen)
            · rcases h4 with heq | ⟨hlx, hly, hbx, hby⟩
              · exact Or.inl heq
              · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
                · rw [hcode_u, List.length_cons]; exact Nat.succ_lt_succ hlx
                · rw [hcode_v, List.length_cons]; exact Nat.succ_lt_succ hly
                · rw [hw_u]; exact hbx
                · rw [hw_v]; exact hby
          · simpa only [parallelBranchHom_intern] using
              metric_bounds_parallel_ne G₀ k₁ k₂ hk x y

/-! ### 3. Embedding into a `(C₀, D₀)`-Good `ℓ_∞`-Tree -/

private abbrev TreeSeq (N : ℕ) := {s : List ℕ // s.length ≤ N}

private lemma take_length_le {l : List ℕ} {N : ℕ} (hl : l.length ≤ N) (k : ℕ) :
    (l.take k).length ≤ N := by
  simp only [List.length_take]; omega

private lemma sum_toLp_single_eq {m : ℕ} (a : Fin m → ℝ) :
    ∑ i : Fin m, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ) : Fin m → ℝ) =
      WithLp.toLp ⊤ a := by
  ext i
  simp [Pi.single_apply]

private lemma norm_toLp_top_single_one {m : ℕ} (j : Fin m) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single j (1 : ℝ) : Fin m → ℝ)‖ = 1 := by
  have : Nonempty (Fin m) := ⟨j⟩
  have h1 : ‖WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single j (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  have h2 : 1 ≤ ‖WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single j (1 : ℝ) : Fin m → ℝ)‖ := by
    simp
  exact le_antisymm h1 h2

private def BranchEquivProp {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (C₀ : ℝ) (x : TreeSeq N → X) : Prop :=
  ∀ {r : List ℕ} (hr : r.length ≤ N) (c : Fin (r.length + 1) → ℝ),
    (∀ {M : ℝ}, 0 ≤ M → (∀ i : Fin (r.length + 1), |c i| ≤ M) →
      ‖∑ i : Fin (r.length + 1), c i • x ⟨r.take i.val, take_length_le hr i.val⟩‖ ≤ C₀ ^ 2 * M) ∧
    (∀ i : Fin (r.length + 1), (C₀ ^ 2)⁻¹ * |c i| ≤
      ‖∑ j : Fin (r.length + 1), c j • x ⟨r.take j.val, take_length_le hr j.val⟩‖)

private lemma branch_equiv_bounds
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {C₀ : ℝ}
    (x : TreeSeq N → X) (hnorm : ∀ s, ‖x s‖ = 1)
    (hbranch : ∀ (s : TreeSeq N), s.val.length = N →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ C₀ ^ 2 ∧ ∀ a : Fin (N + 1) → ℝ,
        A⁻¹ * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖ ≤
          ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ∧
        ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ≤
          B * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖) :
    BranchEquivProp C₀ x := by
  intro r hr c
  let s : TreeSeq N := ⟨r ++ List.replicate (N - r.length) 0, by simp [hr]⟩
  have hs_len : s.val.length = N := by simp [s, hr]
  obtain ⟨A, B, hApos, _, hAB, hbr⟩ := hbranch s hs_len
  have h1_unit := hbr (Pi.single 0 (1 : ℝ) : Fin (N + 1) → ℝ)
  have hlhs_unit : ‖∑ i : Fin (N + 1),
      (Pi.single 0 (1 : ℝ) : Fin (N + 1) → ℝ) i •
        WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ) : Fin (N + 1) → ℝ)‖ = 1 := by
    rw [sum_toLp_single_eq, norm_toLp_top_single_one]
  have hmid_unit : ‖∑ i : Fin (N + 1), (Pi.single 0 (1 : ℝ) : Fin (N + 1) → ℝ) i •
      x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ = 1 := by
    have hsum : (∑ i : Fin (N + 1), (Pi.single 0 (1 : ℝ) : Fin (N + 1) → ℝ) i •
        x ⟨s.val.take i.val, by have := s.property; simp; omega⟩) =
        x ⟨s.val.take (0 : Fin (N + 1)).val,
          by have := s.property; simp only [List.length_take]; omega⟩ := by
      rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hsum, hnorm]
  rw [hlhs_unit, hmid_unit, mul_one, mul_one] at h1_unit
  have hA1 : 1 ≤ A := by
    calc (1 : ℝ) = A⁻¹ * A := (inv_mul_cancel₀ hApos.ne').symm
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right h1_unit.1 hApos.le
      _ = A := one_mul A
  have hB1 : 1 ≤ B := h1_unit.2
  have hA_le : A ≤ C₀ ^ 2 := by nlinarith
  have hB_le : B ≤ C₀ ^ 2 := by nlinarith
  have hC_pos : 0 < C₀ ^ 2 := by nlinarith
  let a : Fin (N + 1) → ℝ := fun j ↦
    if hj : j.val ≤ r.length then c ⟨j.val, Nat.lt_succ_of_le hj⟩ else 0
  have hsum_eq : (∑ j : Fin (N + 1), a j •
      x ⟨s.val.take j.val, by have := s.property; simp; omega⟩) =
      ∑ i : Fin (r.length + 1), c i • x ⟨r.take i.val, take_length_le hr i.val⟩ := by
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ Fin.castLE (Nat.succ_le_succ hr) i)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.val) h)) ?_ ?_
    · intro j _ hj
      by_cases hjr : j.val ≤ r.length
      · refine ⟨⟨j.val, Nat.lt_succ_of_le hjr⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        intro h0
        have htake : s.val.take j.val = r.take j.val := List.take_append_of_le_length hjr
        have hnode : (⟨s.val.take j.val, take_length_le s.property j.val⟩ : TreeSeq N) =
            ⟨r.take j.val, take_length_le hr j.val⟩ := Subtype.ext htake
        simp only [a, hjr, ↓reduceDIte] at hj
        rw [hnode] at hj
        exact hj h0
      · simp [a, hjr] at hj
    · intro i _ _
      have hi_le : i.val ≤ r.length := Nat.lt_succ_iff.mp i.isLt
      have ha_eq : a (Fin.castLE (Nat.succ_le_succ hr) i) = c i := by simp [a, hi_le]
      have htake : s.val.take i.val = r.take i.val := List.take_append_of_le_length hi_le
      have hnode : (⟨r.take i.val, take_length_le hr i.val⟩ : TreeSeq N) =
          ⟨s.val.take i.val, take_length_le s.property i.val⟩ :=
        Subtype.ext htake.symm
      rw [ha_eq, hnode]
      rfl
  have hbr_a := hbr a
  rw [sum_toLp_single_eq, hsum_eq] at hbr_a
  refine ⟨fun {M} hM hle ↦ ?_, fun i ↦ ?_⟩
  · have hnorm_le : ‖WithLp.toLp (⊤ : ℝ≥0∞) a‖ ≤ M := by
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      dsimp only [a]
      split_ifs with hj
      · simpa [Real.norm_eq_abs] using hle ⟨j.val, Nat.lt_succ_of_le hj⟩
      · simpa using hM
    exact hbr_a.2.trans (mul_le_mul hB_le hnorm_le (norm_nonneg _) hC_pos.le)
  · have hinv : (C₀ ^ 2)⁻¹ ≤ A⁻¹ := inv_anti₀ hApos hA_le
    have hi_le : i.val ≤ r.length := Nat.lt_succ_iff.mp i.isLt
    have hci : |c i| ≤ ‖WithLp.toLp (⊤ : ℝ≥0∞) a‖ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp (⊤ : ℝ≥0∞) a)
        (Fin.castLE (Nat.succ_le_succ hr) i)
      simpa [a, hi_le, Real.norm_eq_abs] using hle
    exact (mul_le_mul hinv hci (abs_nonneg _) (inv_nonneg.mpr hApos.le)).trans hbr_a.1

private lemma compat_root_eq {N : ℕ} (σ : ℕ ≃ TreeSeq N)
    (hcompat : ∀ ⦃s t : TreeSeq N⦄, s.val <+: t.val → s ≠ t → σ.symm s < σ.symm t) :
    σ 0 = ⟨[], Nat.zero_le N⟩ := by
  let r₀ : TreeSeq N := ⟨[], Nat.zero_le N⟩
  by_contra hne
  have hlt : σ.symm r₀ < σ.symm (σ 0) :=
    hcompat (List.nil_prefix) (Ne.symm hne)
  rw [Equiv.symm_apply_apply] at hlt
  exact Nat.not_lt_zero _ hlt

private lemma sum_fin_ite_lt {X : Type*} [AddCommMonoid X] {m n : ℕ} (hm : m ≤ n)
    (g : Fin m → X) :
    (∑ j : Fin n, if h : j.val < m then g ⟨j.val, h⟩ else 0) = ∑ j : Fin m, g j := by
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hm j)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin n ↦ z.val) h)) ?_ ?_
  · intro k _ hk
    by_cases hkm : k.val < m
    · refine ⟨⟨k.val, hkm⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
      intro h0
      simp only [hkm, ↓reduceDIte] at hk
      exact hk h0
    · simp [hkm] at hk
  · intro j _ _
    simp [j.isLt]

private lemma branch_diff_decomp
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (x : TreeSeq N → X)
    (G : SimpleGraph.BundleGraph) (hGN : G.treeDepth ≤ N) (f : G.Vert → X)
    (hf_eq : ∀ w : G.Vert, f w =
      (G.level w : ℝ) • x ⟨[], Nat.zero_le N⟩ +
        ∑ i : Fin (G.branchCode w).length, ((G.branchWeights w).getD i.val 0) •
          x ⟨(G.branchCode w).take (i.val + 1),
            take_length_le ((length_branchCode_le_treeDepth G w).trans hGN) (i.val + 1)⟩)
    (u v : G.Vert) :
    let cu := G.branchCode u
    let cv := G.branchCode v
    let m := List.commonPrefixLength cu cv
    let hcuN : cu.length ≤ N := (length_branchCode_le_treeDepth G u).trans hGN
    let hcvN : cv.length ≤ N := (length_branchCode_le_treeDepth G v).trans hGN
    let uCoeff : Fin (cu.length + 1) → ℝ := fun i ↦
      if i.val = 0 then (G.level u : ℝ) - (G.level v : ℝ)
      else if i.val - 1 < m then
        (G.branchWeights u).getD (i.val - 1) 0 - (G.branchWeights v).getD (i.val - 1) 0
      else (G.branchWeights u).getD (i.val - 1) 0
    let vCoeff : Fin (cv.length + 1) → ℝ := fun i ↦
      if i.val = 0 then 0
      else if m ≤ i.val - 1 then (G.branchWeights v).getD (i.val - 1) 0 else 0
    f u - f v =
      (∑ i : Fin (cu.length + 1), uCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩) -
      (∑ i : Fin (cv.length + 1), vCoeff i • x ⟨cv.take i.val, take_length_le hcvN i.val⟩) := by
  intro cu cv m hcuN hcvN uCoeff vCoeff
  have hm_u : m ≤ cu.length := List.commonPrefixLength_le_length_left cu cv
  have hm_v : m ≤ cv.length := List.commonPrefixLength_le_length_right cu cv
  have htake_eq : ∀ j : ℕ, j < m → cu.take (j + 1) = cv.take (j + 1) := fun j hj ↦
    (List.le_commonPrefixLength_iff.mp hj).2.2
  have huPart_expand : (∑ i : Fin (cu.length + 1),
      uCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩) =
      ((G.level u : ℝ) - (G.level v : ℝ)) • x ⟨[], Nat.zero_le N⟩ +
        ∑ j : Fin cu.length, (if j.val < m then
          (G.branchWeights u).getD j.val 0 - (G.branchWeights v).getD j.val 0
        else (G.branchWeights u).getD j.val 0) •
          x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩ := by
    rw [Fin.sum_univ_succ]; simp [uCoeff]
  have hvTail_expand : (∑ i : Fin (cv.length + 1),
      vCoeff i • x ⟨cv.take i.val, take_length_le hcvN i.val⟩) =
      ∑ j : Fin cv.length, (if m ≤ j.val then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩ := by
    rw [Fin.sum_univ_succ]; simp [vCoeff]
  have hsplit_u : (∑ j : Fin cu.length, (if j.val < m then
      (G.branchWeights u).getD j.val 0 - (G.branchWeights v).getD j.val 0
    else (G.branchWeights u).getD j.val 0) •
      x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩) =
      (∑ j : Fin cu.length, (G.branchWeights u).getD j.val 0 •
        x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩) -
      ∑ j : Fin cu.length, (if j.val < m then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [sub_smul]
  have hsplit_v : (∑ j : Fin cv.length, (G.branchWeights v).getD j.val 0 •
      x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩) -
      (∑ j : Fin cv.length, (if m ≤ j.val then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩) =
      ∑ j : Fin cv.length, (if j.val < m then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j.val < m
    · simp [hjm, Nat.not_le_of_lt hjm]
    · simp [hjm, Nat.le_of_not_lt hjm]
  have hpref_match : (∑ j : Fin cu.length, (if j.val < m then
      (G.branchWeights v).getD j.val 0 else 0) •
      x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩) =
      ∑ j : Fin cv.length, (if j.val < m then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩ := by
    let g : Fin m → X := fun j ↦ (G.branchWeights v).getD j.val 0 •
      x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩
    have hL : (∑ j : Fin cu.length, (if j.val < m then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cu.take (j.val + 1), take_length_le hcuN (j.val + 1)⟩) = ∑ j : Fin m, g j := by
      rw [← sum_fin_ite_lt hm_u g]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjm
      · dsimp [g]; congr 2; exact Subtype.ext (htake_eq j.val hjm)
      · simp
    have hR : (∑ j : Fin cv.length, (if j.val < m then (G.branchWeights v).getD j.val 0 else 0) •
        x ⟨cv.take (j.val + 1), take_length_le hcvN (j.val + 1)⟩) = ∑ j : Fin m, g j := by
      rw [← sum_fin_ite_lt hm_v g]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [g]
    rw [hL, hR]
  rw [hf_eq u, hf_eq v, huPart_expand, hvTail_expand, hsplit_u, hpref_match, ← hsplit_v, sub_smul]
  abel

private lemma embedding_upper_bound
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {C₀ : ℝ} (x : TreeSeq N → X) (hbr_all : BranchEquivProp C₀ x)
    (G : SimpleGraph.BundleGraph) (hGN : G.treeDepth ≤ N) (f : G.Vert → X)
    (hf_eq : ∀ w : G.Vert, f w =
      (G.level w : ℝ) • x ⟨[], Nat.zero_le N⟩ +
        ∑ i : Fin (G.branchCode w).length, ((G.branchWeights w).getD i.val 0) •
          x ⟨(G.branchCode w).take (i.val + 1),
            take_length_le ((length_branchCode_le_treeDepth G w).trans hGN) (i.val + 1)⟩)
    (u v : G.Vert) :
    ‖f u - f v‖ ≤ 2 * C₀ ^ 2 * Dist.dist u v := by
  let cu := G.branchCode u
  let cv := G.branchCode v
  let m := List.commonPrefixLength cu cv
  have hcuN : cu.length ≤ N := (length_branchCode_le_treeDepth G u).trans hGN
  have hcvN : cv.length ≤ N := (length_branchCode_le_treeDepth G v).trans hGN
  have hwu_len : (G.branchWeights u).length = cu.length := length_branchWeights_eq G u
  have hwv_len : (G.branchWeights v).length = cv.length := length_branchWeights_eq G v
  have hmb := branchCode_weights_metric_bounds G u v
  dsimp only at hmb
  rcases hmb with ⟨hdiff, hu_tail, hv_tail, -⟩
  let uCoeff : Fin (cu.length + 1) → ℝ := fun i ↦
    if i.val = 0 then (G.level u : ℝ) - (G.level v : ℝ)
    else if i.val - 1 < m then
      (G.branchWeights u).getD (i.val - 1) 0 - (G.branchWeights v).getD (i.val - 1) 0
    else (G.branchWeights u).getD (i.val - 1) 0
  let vCoeff : Fin (cv.length + 1) → ℝ := fun i ↦
    if i.val = 0 then 0 else if m ≤ i.val - 1 then (G.branchWeights v).getD (i.val - 1) 0 else 0
  have hfu_fv := branch_diff_decomp x G hGN f hf_eq u v
  dsimp only at hfu_fv
  have hu_norm : ‖∑ i : Fin (cu.length + 1),
      uCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩‖ ≤ C₀ ^ 2 * Dist.dist u v := by
    refine (hbr_all hcuN uCoeff).1 dist_nonneg fun i ↦ ?_
    by_cases hi0 : i.val = 0
    · simp only [uCoeff, hi0, ↓reduceIte]; exact abs_level_sub_le_dist G u v
    · simp only [uCoeff, hi0, ↓reduceIte]
      split_ifs with hjm
      · exact hdiff (i.val - 1) hjm
      · have hjw : i.val - 1 < (G.branchWeights u).length := by rw [hwu_len]; omega
        have hmem : (G.branchWeights u).getD (i.val - 1) 0 ∈ G.branchWeights u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
          exact List.getElem_mem hjw
        rw [abs_of_nonneg (branchWeights_nonneg_and_le G u _ hmem).1]
        exact hu_tail (i.val - 1) (Nat.le_of_not_lt hjm) hjw
  have hv_norm : ‖∑ i : Fin (cv.length + 1),
      vCoeff i • x ⟨cv.take i.val, take_length_le hcvN i.val⟩‖ ≤ C₀ ^ 2 * Dist.dist u v := by
    refine (hbr_all hcvN vCoeff).1 dist_nonneg fun i ↦ ?_
    by_cases hi0 : i.val = 0
    · simp only [vCoeff, hi0, ↓reduceIte, abs_zero]
      exact dist_nonneg
    · simp only [vCoeff, hi0, ↓reduceIte]
      split_ifs with hjm
      · have hjw : i.val - 1 < (G.branchWeights v).length := by rw [hwv_len]; omega
        have hmem : (G.branchWeights v).getD (i.val - 1) 0 ∈ G.branchWeights v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
          exact List.getElem_mem hjw
        rw [abs_of_nonneg (branchWeights_nonneg_and_le G v _ hmem).1]
        exact hv_tail (i.val - 1) hjm hjw
      · simp
  rw [hfu_fv]
  calc ‖(∑ i : Fin (cu.length + 1), uCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩) -
        (∑ i : Fin (cv.length + 1), vCoeff i • x ⟨cv.take i.val, take_length_le hcvN i.val⟩)‖
      ≤ ‖∑ i : Fin (cu.length + 1), uCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩‖ +
        ‖∑ i : Fin (cv.length + 1), vCoeff i • x ⟨cv.take i.val, take_length_le hcvN i.val⟩‖ :=
          norm_sub_le _ _
    _ ≤ C₀ ^ 2 * Dist.dist u v + C₀ ^ 2 * Dist.dist u v := add_le_add hu_norm hv_norm
    _ = 2 * C₀ ^ 2 * Dist.dist u v := by ring

private lemma sum_range_delta {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} [Fintype ι] {L : ℕ} (idx : ι → ℕ) (hidx : ∀ i, idx i < L)
    (w : ι → ℝ) (y : ℕ → X) :
    (∑ j ∈ Finset.range L, (∑ i : ι, if j = idx i then w i else 0) • y j) =
      ∑ i : ι, w i • y (idx i) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (idx i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_range.mpr (hidx i)) hi

private lemma symm_take_lt_of_lt {N : ℕ} (σ : ℕ ≃ TreeSeq N)
    (hcompat : ∀ ⦃s t : TreeSeq N⦄, s.val <+: t.val → s ≠ t → σ.symm s < σ.symm t)
    {l : List ℕ} (hl : l.length ≤ N) {a b : ℕ} (hab : a < b) (hb : b ≤ l.length) :
    σ.symm ⟨l.take a, take_length_le hl a⟩ < σ.symm ⟨l.take b, take_length_le hl b⟩ := by
  have hpref : l.take a <+: l.take b := by
    have heq : l.take a = (l.take b).take a := by rw [List.take_take, min_eq_left hab.le]
    rw [heq]; exact List.take_prefix _ _
  have hne : (⟨l.take a, take_length_le hl a⟩ : TreeSeq N) ≠ ⟨l.take b, take_length_le hl b⟩ := by
    intro h
    have hlen := congrArg (fun z : TreeSeq N ↦ z.val.length) h
    simp only [List.length_take] at hlen
    omega
  exact hcompat hpref hne

private lemma embedding_lower_bound_aux
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {C₀ D₀ : ℝ} (hC₀ : 1 ≤ C₀) (hD₀ : 1 ≤ D₀)
    (σ : ℕ ≃ TreeSeq N) (x : TreeSeq N → X)
    (hcompat : ∀ ⦃s t : TreeSeq N⦄, s.val <+: t.val → s ≠ t → σ.symm s < σ.symm t)
    (hnorm : ∀ s, ‖x s‖ = 1)
    (hbasic : ∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
      ‖∑ i ∈ Finset.range m, a i • x (σ i)‖ ≤
        D₀ * ‖∑ i ∈ Finset.range k, a i • x (σ i)‖)
    (hbr_all : BranchEquivProp C₀ x)
    (G : SimpleGraph.BundleGraph) (hGN : G.treeDepth ≤ N) (f : G.Vert → X)
    (hf_eq : ∀ w : G.Vert, f w =
      (G.level w : ℝ) • x ⟨[], Nat.zero_le N⟩ +
        ∑ i : Fin (G.branchCode w).length, ((G.branchWeights w).getD i.val 0) •
          x ⟨(G.branchCode w).take (i.val + 1),
            take_length_le ((length_branchCode_le_treeDepth G w).trans hGN) (i.val + 1)⟩)
    (u v : G.Vert)
    (hcase : Dist.dist u v = |(G.level u : ℝ) - (G.level v : ℝ)| ∨
      (List.commonPrefixLength (G.branchCode u) (G.branchCode v) < (G.branchCode u).length ∧
        List.commonPrefixLength (G.branchCode u) (G.branchCode v) < (G.branchCode v).length ∧
        Dist.dist u v ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)|
          ((G.branchWeights u).getD
            (List.commonPrefixLength (G.branchCode u) (G.branchCode v)) 0) ∧
        let m := List.commonPrefixLength (G.branchCode u) (G.branchCode v)
        let su : TreeSeq N := ⟨(G.branchCode u).take (m + 1),
          take_length_le ((length_branchCode_le_treeDepth G u).trans hGN) (m + 1)⟩
        let sv : TreeSeq N := ⟨(G.branchCode v).take (m + 1),
          take_length_le ((length_branchCode_le_treeDepth G v).trans hGN) (m + 1)⟩
        σ.symm su < σ.symm sv)) :
    Dist.dist u v ≤ 3 * C₀ ^ 2 * D₀ * ‖f u - f v‖ := by
  let cu := G.branchCode u
  let cv := G.branchCode v
  let m := List.commonPrefixLength cu cv
  have hcuN : cu.length ≤ N := (length_branchCode_le_treeDepth G u).trans hGN
  have hcvN : cv.length ≤ N := (length_branchCode_le_treeDepth G v).trans hGN
  have hσ0 : σ 0 = ⟨[], Nat.zero_le N⟩ := compat_root_eq σ hcompat
  let idxU : Fin cu.length → ℕ := fun i ↦
    σ.symm ⟨cu.take (i.val + 1), take_length_le hcuN (i.val + 1)⟩
  let idxV : Fin cv.length → ℕ := fun i ↦
    σ.symm ⟨cv.take (i.val + 1), take_length_le hcvN (i.val + 1)⟩
  let M : ℕ := (Finset.univ.sup idxU) + (Finset.univ.sup idxV)
  have hidxU_le : ∀ i : Fin cu.length, idxU i < M + 1 := fun i ↦ by
    have : idxU i ≤ Finset.univ.sup idxU := Finset.le_sup (f := idxU) (Finset.mem_univ i)
    omega
  have hidxV_le : ∀ i : Fin cv.length, idxV i < M + 1 := fun i ↦ by
    have : idxV i ≤ Finset.univ.sup idxV := Finset.le_sup (f := idxV) (Finset.mem_univ i)
    omega
  have hidxU_pos : ∀ i : Fin cu.length, 0 < idxU i := fun i ↦ by
    by_contra h0
    have hz : idxU i = 0 := Nat.eq_zero_of_not_pos h0
    have heq := congrArg (fun z : TreeSeq N ↦ z.val.length) ((σ.symm_apply_eq.mp hz).trans hσ0)
    simp only [List.length_take, List.length_nil] at heq
    have : i.val + 1 ≤ cu.length := i.isLt; omega
  have hidxV_pos : ∀ i : Fin cv.length, 0 < idxV i := fun i ↦ by
    by_contra h0
    have hz : idxV i = 0 := Nat.eq_zero_of_not_pos h0
    have heq := congrArg (fun z : TreeSeq N ↦ z.val.length) ((σ.symm_apply_eq.mp hz).trans hσ0)
    simp only [List.length_take, List.length_nil] at heq
    have : i.val + 1 ≤ cv.length := i.isLt; omega
  let uTailCoeff : Fin cu.length → ℝ := fun i ↦
    if i.val < m then (G.branchWeights u).getD i.val 0 - (G.branchWeights v).getD i.val 0
    else (G.branchWeights u).getD i.val 0
  let vTailCoeff : Fin cv.length → ℝ := fun i ↦
    if m ≤ i.val then (G.branchWeights v).getD i.val 0 else 0
  let cRoot : ℕ → ℝ := fun j ↦ if j = 0 then (G.level u : ℝ) - (G.level v : ℝ) else 0
  let cU : ℕ → ℝ := fun j ↦ ∑ i : Fin cu.length, if j = idxU i then uTailCoeff i else 0
  let cV : ℕ → ℝ := fun j ↦ ∑ i : Fin cv.length, if j = idxV i then vTailCoeff i else 0
  let c : ℕ → ℝ := fun j ↦ cRoot j + cU j - cV j
  have hsum_full : (∑ j ∈ Finset.range (M + 1), c j • x (σ j)) = f u - f v := by
    have hR : (∑ j ∈ Finset.range (M + 1), cRoot j • x (σ j)) =
        ((G.level u : ℝ) - (G.level v : ℝ)) • x ⟨[], Nat.zero_le N⟩ := by
      rw [Finset.sum_eq_single 0]
      · simp [cRoot, hσ0]
      · intro j _ hj; simp [cRoot, hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h0
    have hU : (∑ j ∈ Finset.range (M + 1), cU j • x (σ j)) =
        ∑ i : Fin cu.length, uTailCoeff i •
          x ⟨cu.take (i.val + 1), take_length_le hcuN (i.val + 1)⟩ := by
      simpa [idxU] using sum_range_delta idxU hidxU_le uTailCoeff (fun j ↦ x (σ j))
    have hV : (∑ j ∈ Finset.range (M + 1), cV j • x (σ j)) =
        ∑ i : Fin cv.length, vTailCoeff i •
          x ⟨cv.take (i.val + 1), take_length_le hcvN (i.val + 1)⟩ := by
      simpa [idxV] using sum_range_delta idxV hidxV_le vTailCoeff (fun j ↦ x (σ j))
    have hsplit : (∑ j ∈ Finset.range (M + 1), c j • x (σ j)) =
        (∑ j ∈ Finset.range (M + 1), cRoot j • x (σ j)) +
          (∑ j ∈ Finset.range (M + 1), cU j • x (σ j)) -
          (∑ j ∈ Finset.range (M + 1), cV j • x (σ j)) := by
      simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdecomp := branch_diff_decomp x G hGN f hf_eq u v
    dsimp only at hdecomp
    rw [hdecomp, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Nat.add_one_sub_one, zero_smul, zero_add]
    rw [hsplit, hR, hU, hV]
    rfl
  have hC_ge : 1 ≤ C₀ ^ 2 := by nlinarith
  rcases hcase with hlev_eq | ⟨hmu, hmv, hd_le, hsu_lt⟩
  · have hproj1 : (∑ j ∈ Finset.range 1, c j • x (σ j)) =
        ((G.level u : ℝ) - (G.level v : ℝ)) • x ⟨[], Nat.zero_le N⟩ := by
      rw [Finset.range_one, Finset.sum_singleton]
      have hcU0 : cU 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right_iff]; intro h0; exact absurd h0.symm (hidxU_pos i).ne'
      have hcV0 : cV 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right_iff]; intro h0; exact absurd h0.symm (hidxV_pos i).ne'
      simp [c, cRoot, hcU0, hcV0, hσ0]
    have hbasic1 := hbasic (Nat.succ_le_succ (Nat.zero_le M)) c
    rw [hproj1, hsum_full, norm_smul, Real.norm_eq_abs, hnorm, mul_one, ← hlev_eq] at hbasic1
    calc Dist.dist u v ≤ D₀ * ‖f u - f v‖ := hbasic1
      _ = 1 * (D₀ * ‖f u - f v‖) := (one_mul _).symm
      _ ≤ (3 * C₀ ^ 2) * (D₀ * ‖f u - f v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (norm_nonneg _))
      _ = 3 * C₀ ^ 2 * D₀ * ‖f u - f v‖ := by ring
  · have hmu' : m < cu.length := hmu
    have hmv' : m < cv.length := hmv
    let su : TreeSeq N := ⟨cu.take (m + 1), take_length_le hcuN (m + 1)⟩
    let sv : TreeSeq N := ⟨cv.take (m + 1), take_length_le hcvN (m + 1)⟩
    let K : ℕ := σ.symm su + 1
    have hK_le : K ≤ M + 1 := hidxU_le ⟨m, hmu'⟩
    have hidxU_lt_K : ∀ i : Fin cu.length, i.val ≤ m → idxU i < K := fun i him ↦ by
      rcases lt_or_eq_of_le him with hlt | heq
      · exact Nat.lt_succ_of_lt
          (symm_take_lt_of_lt σ hcompat hcuN (by omega : i.val + 1 < m + 1) hmu')
      · have : idxU i = σ.symm su := by
          dsimp [idxU, su]; congr 1; exact Subtype.ext (by rw [heq])
        rw [this]; exact Nat.lt_succ_self _
    have hidxU_ge_K : ∀ i : Fin cu.length, m < i.val → ¬ idxU i < K := fun i hlt ↦ by
      have hgt := symm_take_lt_of_lt σ hcompat hcuN (by omega : m + 1 < i.val + 1) i.isLt
      dsimp [K, idxU, su] at hgt ⊢; omega
    have hidxV_ge_K : ∀ i : Fin cv.length, m ≤ i.val → ¬ idxV i < K := fun i him ↦ by
      rcases lt_or_eq_of_le him with hlt | heq
      · have hgt := symm_take_lt_of_lt σ hcompat hcvN (by omega : m + 1 < i.val + 1) i.isLt
        have hsu_lt' : σ.symm su <
            σ.symm ⟨cv.take (m + 1), take_length_le hcvN (m + 1)⟩ := hsu_lt
        dsimp [K, idxV] at hgt ⊢; omega
      · have : idxV i = σ.symm sv := by
          dsimp [idxV, sv]; congr 1; exact Subtype.ext (by rw [← heq])
        rw [this]; dsimp [K]; have : σ.symm su < σ.symm sv := hsu_lt; omega
    let bCoeff : Fin (cu.length + 1) → ℝ := fun i ↦
      if hi0 : i.val = 0 then (G.level u : ℝ) - (G.level v : ℝ)
      else if i.val - 1 ≤ m then uTailCoeff ⟨i.val - 1, by omega⟩ else 0
    have hprojK : (∑ j ∈ Finset.range K, c j • x (σ j)) =
        ∑ i : Fin (cu.length + 1), bCoeff i • x ⟨cu.take i.val, take_length_le hcuN i.val⟩ := by
      have hRK : (∑ j ∈ Finset.range K, cRoot j • x (σ j)) =
          ((G.level u : ℝ) - (G.level v : ℝ)) • x ⟨[], Nat.zero_le N⟩ := by
        rw [Finset.sum_eq_single 0]
        · simp [cRoot, hσ0]
        · intro j _ hj; simp [cRoot, hj]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
      have hUK : (∑ j ∈ Finset.range K, cU j • x (σ j)) =
          ∑ i : Fin cu.length, (if i.val ≤ m then uTailCoeff i else 0) •
            x ⟨cu.take (i.val + 1), take_length_le hcuN (i.val + 1)⟩ := by
        simp only [cU, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases him : i.val ≤ m
        · simp only [him, ↓reduceIte]
          rw [Finset.sum_eq_single (idxU i)]
          · simp [idxU]
          · intro j _ hj; simp [hj]
          · intro hi; exact absurd (Finset.mem_range.mpr (hidxU_lt_K i him)) hi
        · have hgt : m < i.val := Nat.lt_of_not_le him
          simp only [him, ↓reduceIte, zero_smul]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ idxU i := fun heq ↦ hidxU_ge_K i hgt (heq ▸ Finset.mem_range.mp hj)
          simp [hne]
      have hVK : (∑ j ∈ Finset.range K, cV j • x (σ j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hcVj : cV j = 0 := Finset.sum_eq_zero fun i _ ↦ by
          by_cases him : m ≤ i.val
          · have hne : j ≠ idxV i := fun heq ↦ hidxV_ge_K i him (heq ▸ Finset.mem_range.mp hj)
            simp [hne]
          · simp [vTailCoeff, him]
        rw [hcVj, zero_smul]
      have hsplitK : (∑ j ∈ Finset.range K, c j • x (σ j)) =
          (∑ j ∈ Finset.range K, cRoot j • x (σ j)) +
            (∑ j ∈ Finset.range K, cU j • x (σ j)) -
            (∑ j ∈ Finset.range K, cV j • x (σ j)) := by
        simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplitK, hRK, hUK, hVK, sub_zero, Fin.sum_univ_succ]
      simp [bCoeff]
    have hbr := (hbr_all hcuN bCoeff).2
    have h0_le : (C₀ ^ 2)⁻¹ * |(G.level u : ℝ) - (G.level v : ℝ)| ≤
        ‖∑ j ∈ Finset.range K, c j • x (σ j)‖ := by
      rw [hprojK]; simpa [bCoeff] using hbr 0
    have hm_w_nn : 0 ≤ (G.branchWeights u).getD m 0 := by
      have hmw : m < (G.branchWeights u).length := by rw [length_branchWeights_eq]; exact hmu'
      have hmem : (G.branchWeights u).getD m 0 ∈ G.branchWeights u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmw, Option.getD_some]
        exact List.getElem_mem hmw
      exact (branchWeights_nonneg_and_le G u _ hmem).1
    have hm_le : (C₀ ^ 2)⁻¹ * (G.branchWeights u).getD m 0 ≤
        ‖∑ j ∈ Finset.range K, c j • x (σ j)‖ := by
      have hspec := hbr ⟨m + 1, Nat.succ_lt_succ hmu'⟩
      have hb_m : bCoeff ⟨m + 1, Nat.succ_lt_succ hmu'⟩ = (G.branchWeights u).getD m 0 := by
        simp [bCoeff, uTailCoeff]
      rw [hb_m, abs_of_nonneg hm_w_nn] at hspec
      rwa [hprojK]
    have hC_pos : 0 < C₀ ^ 2 := by positivity
    have hmax_le : max |(G.level u : ℝ) - (G.level v : ℝ)| ((G.branchWeights u).getD m 0) ≤
        C₀ ^ 2 * ‖∑ j ∈ Finset.range K, c j • x (σ j)‖ := by
      rw [max_le_iff]
      exact ⟨(inv_mul_le_iff₀ hC_pos).mp h0_le, (inv_mul_le_iff₀ hC_pos).mp hm_le⟩
    have hbasicK := hbasic hK_le c
    rw [hsum_full] at hbasicK
    calc Dist.dist u v
        ≤ 3 * max |(G.level u : ℝ) - (G.level v : ℝ)| ((G.branchWeights u).getD m 0) := hd_le
      _ ≤ 3 * (C₀ ^ 2 * ‖∑ j ∈ Finset.range K, c j • x (σ j)‖) := by linarith
      _ ≤ 3 * (C₀ ^ 2 * (D₀ * ‖f u - f v‖)) := by gcongr
      _ = 3 * C₀ ^ 2 * D₀ * ‖f u - f v‖ := by ring

/-- **Swift's Bundle-Graph Tree-Coding Embedding Theorem**: if a real normed space `X` contains
a `(C₀, D₀)`-good $\ell_\infty$-tree of height `N` (`1 ≤ C₀`, `1 ≤ D₀`), then any
bundle graph `G` with `G.treeDepth ≤ N` bi-Lipschitz embeds into `X` with distortion at most
`6 * C₀ ^ 4 * D₀`. -/
theorem exists_biLipschitz_of_goodLinftyTree
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {C₀ D₀ : ℝ} (hC₀ : 1 ≤ C₀) (hD₀ : 1 ≤ D₀)
    (σ : ℕ ≃ {s : List ℕ // s.length ≤ N})
    (x : {s : List ℕ // s.length ≤ N} → X)
    (hcompat : ∀ ⦃s t : {s : List ℕ // s.length ≤ N}⦄,
      s.val <+: t.val → s ≠ t → σ.symm s < σ.symm t)
    (hnorm : ∀ s, ‖x s‖ = 1)
    (hbasic : ∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
      ‖∑ i ∈ Finset.range m, a i • x (σ i)‖ ≤
        D₀ * ‖∑ i ∈ Finset.range k, a i • x (σ i)‖)
    (hbranch : ∀ (s : {s : List ℕ // s.length ≤ N}), s.val.length = N →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ C₀ ^ 2 ∧ ∀ a : Fin (N + 1) → ℝ,
        A⁻¹ * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖ ≤
          ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ∧
        ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ≤
          B * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖)
    (G : SimpleGraph.BundleGraph) (hGN : G.treeDepth ≤ N) :
    ∃ f : G.Vert → X, Metric.IsBiLipschitzDistortion (6 * C₀ ^ 4 * D₀) f := by
  have hbr_all : BranchEquivProp C₀ x := branch_equiv_bounds x hnorm hbranch
  let f : G.Vert → X := fun u ↦
    (G.level u : ℝ) • x ⟨[], Nat.zero_le N⟩ +
      ∑ i : Fin (G.branchCode u).length, ((G.branchWeights u).getD i.val 0) •
        x ⟨(G.branchCode u).take (i.val + 1),
          take_length_le ((length_branchCode_le_treeDepth G u).trans hGN) (i.val + 1)⟩
  have hf_eq : ∀ w : G.Vert, f w =
      (G.level w : ℝ) • x ⟨[], Nat.zero_le N⟩ +
        ∑ i : Fin (G.branchCode w).length, ((G.branchWeights w).getD i.val 0) •
          x ⟨(G.branchCode w).take (i.val + 1),
            take_length_le ((length_branchCode_le_treeDepth G w).trans hGN) (i.val + 1)⟩ :=
    fun _ ↦ rfl
  have ha_pos : 0 < (3 * C₀ ^ 2 * D₀)⁻¹ := by positivity
  have hba : (2 * C₀ ^ 2) / (3 * C₀ ^ 2 * D₀)⁻¹ ≤ 6 * C₀ ^ 4 * D₀ := by
    have hC0 : C₀ ≠ 0 := by linarith
    have hD0 : D₀ ≠ 0 := by linarith
    have heq : (2 * C₀ ^ 2) / (3 * C₀ ^ 2 * D₀)⁻¹ = 6 * C₀ ^ 4 * D₀ := by
      field_simp; ring
    exact le_of_eq heq
  refine ⟨f, Metric.IsBiLipschitzDistortion.of_dist_bounds ha_pos hba fun u v ↦ ?_⟩
  rw [_root_.dist_eq_norm]
  have hup := embedding_upper_bound x hbr_all G hGN f hf_eq u v
  have hlo : (3 * C₀ ^ 2 * D₀)⁻¹ * Dist.dist u v ≤ ‖f u - f v‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have hmb := branchCode_weights_metric_bounds G u v
    dsimp only at hmb
    rcases hmb.2.2.2 with hlev | ⟨hmu, hmv, hbu, hbv⟩
    · exact embedding_lower_bound_aux hC₀ hD₀ σ x hcompat hnorm hbasic hbr_all G hGN f hf_eq
        u v (Or.inl hlev)
    · let m := List.commonPrefixLength (G.branchCode u) (G.branchCode v)
      let su : TreeSeq N := ⟨(G.branchCode u).take (m + 1),
        take_length_le ((length_branchCode_le_treeDepth G u).trans hGN) (m + 1)⟩
      let sv : TreeSeq N := ⟨(G.branchCode v).take (m + 1),
        take_length_le ((length_branchCode_le_treeDepth G v).trans hGN) (m + 1)⟩
      have hne : su ≠ sv := by
        intro heq
        have htake : (G.branchCode u).take (m + 1) = (G.branchCode v).take (m + 1) :=
          congrArg Subtype.val heq
        have hle : m + 1 ≤ m := List.le_commonPrefixLength_iff.mpr ⟨hmu, hmv, htake⟩
        omega
      have hsymm_ne : σ.symm su ≠ σ.symm sv := fun h ↦ hne (σ.symm.injective h)
      rcases lt_or_gt_of_ne hsymm_ne with hlt | hgt
      · exact embedding_lower_bound_aux hC₀ hD₀ σ x hcompat hnorm hbasic hbr_all G hGN f hf_eq
          u v (Or.inr ⟨hmu, hmv, hbu, hlt⟩)
      · have hcomm_m : List.commonPrefixLength (G.branchCode v) (G.branchCode u) = m :=
          List.commonPrefixLength_comm _ _
        have hbv' : Dist.dist v u ≤ 3 * max |(G.level v : ℝ) - (G.level u : ℝ)|
            ((G.branchWeights v).getD
              (List.commonPrefixLength (G.branchCode v) (G.branchCode u)) 0) := by
          rw [_root_.dist_comm, abs_sub_comm (G.level v : ℝ) (G.level u : ℝ), hcomm_m]
          exact hbv
        have hres := embedding_lower_bound_aux hC₀ hD₀ σ x hcompat hnorm hbasic hbr_all G hGN f
          hf_eq v u (Or.inr ⟨by rw [hcomm_m]; exact hmv, by rw [hcomm_m]; exact hmu, hbv',
            by simpa only [hcomm_m] using hgt⟩)
        rwa [_root_.dist_comm, norm_sub_rev] at hres
  exact ⟨hlo, hup⟩

end SimpleGraph.BundleGraph

end
