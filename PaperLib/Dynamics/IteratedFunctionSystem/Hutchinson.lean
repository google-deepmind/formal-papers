module

public import TauCeti.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Hyperbolic Iterated Function Systems, Open Set Condition, and the Hutchinson–Barnsley Attractor

This module develops Hausdorff distance Lipschitz image bounds, canonical indexed iterated function
systems (IFS) `w : ι → X → X`, hyperbolicity predicates, the Open Set Condition, contracting
similarities, the set-level and hyperspace Hutchinson union operators, and the Hutchinson–Barnsley
attractor theorem on nonempty compact subsets:
1. **Hausdorff distances under Lipschitz maps**: real-valued Hausdorff Lipschitz image bound
   `LipschitzWith.hausdorffDist_image_le` together with the hyperspace
   `TopologicalSpace.NonemptyCompacts.map` Lipschitz bounds
   `TopologicalSpace.NonemptyCompacts.edist_eq`,
   `TopologicalSpace.NonemptyCompacts.lipschitzWith_map`, and
   `TopologicalSpace.NonemptyCompacts.dist_map_le`, building on
   `LipschitzWith.hausdorffEDist_image_le_of_nonempty` from `TauCeti`.
2. **Hyperbolicity, Open Set Condition, contracting similarities, and concrete witnesses**:
   contraction predicates `Dynamics.IsHyperbolicIFSWith` and `Dynamics.IsHyperbolicIFS`, the Open
   Set Condition `Dynamics.SatisfiesOSC`, contracting similarities
   `Dynamics.IsContractingSimilarity`, hyperbolicity of finite families of contracting similarities
   `Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity`, and concrete two-branch affine
   witnesses `Dynamics.halfContractionIFS` and `Dynamics.identityIFS` on $\mathbb{R}$.
3. **Hutchinson operators, unique compact attractor, forward invariance, and conjugacy**: the
   set-level union operator `Dynamics.setHutchinsonOp`, the hyperspace operator
   `Dynamics.hutchinsonOp` on `TopologicalSpace.NonemptyCompacts`, Hausdorff contractivity
   `Dynamics.contractingWith_hutchinsonOp`, the unique compact attractor
   `Dynamics.IsHyperbolicIFS.attractor` and `Dynamics.IsHyperbolicIFSWith.attractor` with factor
   independence `Dynamics.IsHyperbolicIFSWith.attractor_eq`, geometric iterate convergence
   `Dynamics.dist_iterate_hutchinsonOp_attractor_le` and `Dynamics.tendsto_iterate_hutchinsonOp`,
   closed forward-invariant set containment `Dynamics.attractor_subset_of_mapsTo`, and equivariance
   under homeomorphic semi-conjugacy `Dynamics.map_homeomorph_attractor_eq` and
   `Dynamics.symm_image_attractor_eq`.

## Main declarations

- `LipschitzWith.hausdorffDist_image_le`, `TopologicalSpace.NonemptyCompacts.edist_eq`,
  `TopologicalSpace.NonemptyCompacts.lipschitzWith_map`,
  `TopologicalSpace.NonemptyCompacts.dist_map_le`: Lipschitz bounds for real-valued Hausdorff
  distances of set images and `TopologicalSpace.NonemptyCompacts.map`.
- `Dynamics.IsHyperbolicIFSWith`, `Dynamics.IsHyperbolicIFS`, `Dynamics.SatisfiesOSC`,
  `Dynamics.IsContractingSimilarity`, `Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity`,
  `Dynamics.halfContractionIFS`, `Dynamics.identityIFS`: hyperbolicity, Open Set Condition,
  contracting similarities, and positive/negative witnesses on $\mathbb{R}$.
- `Dynamics.setHutchinsonOp`, `Dynamics.hutchinsonOp`, `Dynamics.lipschitzWith_hutchinsonOp`,
  `Dynamics.dist_hutchinsonOp_le`, `Dynamics.contractingWith_hutchinsonOp`,
  `Dynamics.existsUnique_fixedPoint_hutchinsonOp`, `Dynamics.IsHyperbolicIFSWith.attractor`,
  `Dynamics.IsHyperbolicIFS.attractor`, `Dynamics.IsHyperbolicIFSWith.attractor_eq`,
  `Dynamics.hutchinsonOp_attractor`, `Dynamics.iUnion_image_attractor`,
  `Dynamics.eq_attractor_of_iUnion_image_eq`, `Dynamics.tendsto_iterate_hutchinsonOp`,
  `Dynamics.dist_iterate_hutchinsonOp_attractor_le`, `Dynamics.attractor_subset_of_mapsTo`,
  `Dynamics.attractor_le_of_hutchinsonOp_le`, `Dynamics.map_homeomorph_attractor_eq`,
  `Dynamics.symm_image_attractor_eq`: set-level and hyperspace Hutchinson operators and the
  Hutchinson–Barnsley attractor API.

## Source correspondence

- `sec:hutchinson-attractor`: module overview
- `def:ifs-hutchinson`: `Dynamics.IsHyperbolicIFSWith`, `Dynamics.isHyperbolicIFSWith_def`,
  `Dynamics.isHyperbolicIFSWith_iff`, `Dynamics.IsHyperbolicIFSWith.lt_one`,
  `Dynamics.IsHyperbolicIFSWith.lipschitzWith`, `Dynamics.IsHyperbolicIFSWith.contractingWith`,
  `Dynamics.IsHyperbolicIFSWith.continuous`, `Dynamics.IsHyperbolicIFSWith.dist_le_mul`,
  `Dynamics.IsHyperbolicIFSWith.weaken`, `Dynamics.isHyperbolicIFSWith_of_dist_le`,
  `Dynamics.IsHyperbolicIFS`, `Dynamics.isHyperbolicIFS_def`, `Dynamics.isHyperbolicIFS_iff`,
  `Dynamics.IsHyperbolicIFSWith.isHyperbolicIFS`, `Dynamics.IsHyperbolicIFS.continuous`,
  `Dynamics.setHutchinsonOp`, `Dynamics.setHutchinsonOp_def`, `Dynamics.setHutchinsonOp_apply`,
  `Dynamics.mem_setHutchinsonOp_iff`, `Dynamics.image_subset_setHutchinsonOp`,
  `Dynamics.mono_setHutchinsonOp`, `Dynamics.setHutchinsonOp_mono`,
  `Dynamics.setHutchinsonOp_subset_of_mapsTo`, `Dynamics.hutchinsonOp`,
  `Dynamics.hutchinsonOp_def`, `Dynamics.coe_hutchinsonOp`,
  `Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp`, `Dynamics.mem_hutchinsonOp`,
  `Dynamics.map_le_hutchinsonOp`, `Dynamics.image_subset_hutchinsonOp`,
  `Dynamics.mono_hutchinsonOp`, `Dynamics.hutchinsonOp_mono`,
  `Dynamics.hutchinsonOp_le_of_mapsTo`, `Dynamics.SatisfiesOSC`, `Dynamics.satisfiesOSC_def`,
  `Dynamics.satisfiesOSC_iff`, `Dynamics.IsContractingSimilarity`,
  `Dynamics.isContractingSimilarity_def`, `Dynamics.isContractingSimilarity_iff`,
  `Dynamics.IsContractingSimilarity.pos`, `Dynamics.IsContractingSimilarity.lt_one`,
  `Dynamics.IsContractingSimilarity.dist_eq`
- `ex:ifs-hyperbolic-witnesses`: `Dynamics.halfContractionIFS`,
  `Dynamics.halfContractionIFS_def`, `Dynamics.halfContractionIFS_apply`,
  `Dynamics.isContractingSimilarity_halfContractionIFS`,
  `Dynamics.isHyperbolicIFSWith_halfContractionIFS`,
  `Dynamics.isHyperbolicIFS_halfContractionIFS`, `Dynamics.satisfiesOSC_halfContractionIFS`,
  `Dynamics.identityIFS`, `Dynamics.identityIFS_def`, `Dynamics.identityIFS_apply`,
  `Dynamics.not_isContractingSimilarity_identityIFS`,
  `Dynamics.not_isHyperbolicIFSWith_identityIFS`, `Dynamics.not_isHyperbolicIFS_identityIFS`,
  `Dynamics.not_satisfiesOSC_identityIFS`, `Dynamics.exists_isContractingSimilarity`,
  `Dynamics.exists_not_isContractingSimilarity`, `Dynamics.exists_isHyperbolicIFSWith`,
  `Dynamics.exists_not_isHyperbolicIFSWith`, `Dynamics.exists_isHyperbolicIFS`,
  `Dynamics.exists_not_isHyperbolicIFS`, `Dynamics.exists_satisfiesOSC`,
  `Dynamics.exists_not_satisfiesOSC`
- `lem:hausdorff-lipschitz-image`: `LipschitzWith.hausdorffDist_image_le`,
  `TopologicalSpace.NonemptyCompacts.edist_eq`,
  `TopologicalSpace.NonemptyCompacts.lipschitzWith_map`,
  `TopologicalSpace.NonemptyCompacts.dist_map_le` (building on
  `LipschitzWith.hausdorffEDist_image_le_of_nonempty` from `TauCeti`)
- `thm:hutchinson-attractor`: `Dynamics.lipschitzWith_hutchinsonOp`,
  `Dynamics.dist_hutchinsonOp_le`, `Dynamics.contractingWith_hutchinsonOp`,
  `Dynamics.IsHyperbolicIFSWith.attractor`, `Dynamics.IsHyperbolicIFSWith.attractor_def`,
  `Dynamics.IsHyperbolicIFS.attractor`, `Dynamics.IsHyperbolicIFS.attractor_def`,
  `Dynamics.IsHyperbolicIFSWith.attractor_eq_attractor`,
  `Dynamics.IsHyperbolicIFSWith.attractor_eq`, `Dynamics.hutchinsonOp_attractor`,
  `Dynamics.iUnion_image_attractor`, `Dynamics.map_attractor_le`,
  `Dynamics.image_attractor_subset`, `Dynamics.eq_attractor_of_iUnion_image_eq`,
  `Dynamics.existsUnique_fixedPoint_hutchinsonOp`, `Dynamics.tendsto_iterate_hutchinsonOp`,
  `Dynamics.dist_iterate_hutchinsonOp_attractor_le`,
  `Dynamics.IsContractingSimilarity.lipschitzWith`,
  `Dynamics.IsContractingSimilarity.contractingWith`,
  `Dynamics.IsContractingSimilarity.continuous`,
  `Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity`,
  `Dynamics.isHyperbolicIFSWith_sup'_of_isContractingSimilarity`,
  `Dynamics.isHyperbolicIFS_of_isContractingSimilarity`
- `prop:attractor-invariance-conjugacy`: `Dynamics.attractor_subset_of_mapsTo`,
  `Dynamics.attractor_le_of_hutchinsonOp_le`, `Dynamics.map_homeomorph_attractor_eq`,
  `Dynamics.symm_image_attractor_eq`
-/

@[expose] public section

section HausdorffLipschitzImage

open Set TopologicalSpace Metric ENNReal
open scoped NNReal

/-- For a $k$-Lipschitz map $f : X \to Y$ between pseudometric spaces and nonempty subsets
$s, t \subseteq X$ at finite Hausdorff extended distance, the real-valued Hausdorff distance
satisfies $d_{\mathrm{H}}(f(s), f(t)) \le k\, d_{\mathrm{H}}(s, t)$. -/
theorem LipschitzWith.hausdorffDist_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : ℝ≥0} {f : X → Y} (hf : LipschitzWith k f)
    {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) (hfin : hausdorffEDist s t ≠ ⊤) :
    hausdorffDist (f '' s) (f '' t) ≤ k * hausdorffDist s t := by
  rw [hausdorffDist, hausdorffDist, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top coe_ne_top hfin)
    (hf.hausdorffEDist_image_le_of_nonempty hs ht)

/-- The extended distance on `TopologicalSpace.NonemptyCompacts X` equals the Hausdorff extended
distance between the underlying nonempty compact sets. -/
theorem TopologicalSpace.NonemptyCompacts.edist_eq {X : Type*} [EMetricSpace X]
    (A B : NonemptyCompacts X) :
    edist A B = hausdorffEDist (A : Set X) (B : Set X) :=
  rfl

/-- If $f : X \to Y$ is $k$-Lipschitz between extended metric spaces, then the induced image map
`TopologicalSpace.NonemptyCompacts.map f hf.continuous` is $k$-Lipschitz with respect to the
Hausdorff extended metric. -/
theorem TopologicalSpace.NonemptyCompacts.lipschitzWith_map {X Y : Type*}
    [EMetricSpace X] [EMetricSpace Y] {k : ℝ≥0} {f : X → Y} (hf : LipschitzWith k f) :
    LipschitzWith k (NonemptyCompacts.map f hf.continuous) :=
  fun A B ↦ hf.hausdorffEDist_image_le_of_nonempty A.nonempty B.nonempty

/-- For a $k$-Lipschitz map $f : X \to Y$ between metric spaces, the induced image map on
`TopologicalSpace.NonemptyCompacts` satisfies
$d_{\mathrm{H}}(f(A), f(B)) \le k\, d_{\mathrm{H}}(A, B)$. -/
theorem TopologicalSpace.NonemptyCompacts.dist_map_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {k : ℝ≥0} {f : X → Y} (hf : LipschitzWith k f)
    (A B : NonemptyCompacts X) :
    dist (A.map f hf.continuous) (B.map f hf.continuous) ≤ k * dist A B :=
  (NonemptyCompacts.lipschitzWith_map hf).dist_le_mul A B

end HausdorffLipschitzImage

namespace Dynamics

section HyperbolicityOSCAndSimilarities

open Set
open scoped NNReal

variable {ι X : Type*}

/-- An indexed iterated function system $w : \iota \to X \to X$ on a pseudo-extended-metric space
$X$ is hyperbolic with contraction factor $r \in \mathbb{R}_{\ge 0}$ if $r < 1$ and each map $w_i$
is $r$-Lipschitz. -/
def IsHyperbolicIFSWith [PseudoEMetricSpace X] (r : ℝ≥0) (w : ι → X → X) : Prop :=
  r < 1 ∧ ∀ i : ι, LipschitzWith r (w i)

/-- Definitional equality for `Dynamics.IsHyperbolicIFSWith`. -/
lemma isHyperbolicIFSWith_def [PseudoEMetricSpace X] (r : ℝ≥0) (w : ι → X → X) :
    IsHyperbolicIFSWith r w = (r < 1 ∧ ∀ i : ι, LipschitzWith r (w i)) :=
  rfl

/-- Simp characterization of `Dynamics.IsHyperbolicIFSWith`. -/
@[simp, grind =]
lemma isHyperbolicIFSWith_iff [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X} :
    IsHyperbolicIFSWith r w ↔ r < 1 ∧ ∀ i : ι, LipschitzWith r (w i) :=
  Iff.rfl

/-- If $w$ is hyperbolic with contraction factor $r$, then $r < 1$. -/
lemma IsHyperbolicIFSWith.lt_one [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) : r < 1 :=
  h.1

/-- If $w$ is hyperbolic with contraction factor $r$, then each map $w_i$ is $r$-Lipschitz. -/
lemma IsHyperbolicIFSWith.lipschitzWith [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) (i : ι) : LipschitzWith r (w i) :=
  h.2 i

/-- If $w$ is hyperbolic with contraction factor $r$ on an extended metric space, then each map
$w_i$ is a strict contraction with factor $r$. -/
lemma IsHyperbolicIFSWith.contractingWith [EMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) (i : ι) : ContractingWith r (w i) :=
  ⟨h.1, h.2 i⟩

/-- If $w$ is hyperbolic with contraction factor $r$, then each map $w_i$ is continuous. -/
lemma IsHyperbolicIFSWith.continuous [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) (i : ι) : Continuous (w i) :=
  (h.2 i).continuous

/-- Distance contraction bound $\mathrm{dist}(w_i(x), w_i(y)) \le r\, \mathrm{dist}(x, y)$ for each
branch of an IFS hyperbolic with contraction factor $r$ on a pseudometric space. -/
lemma IsHyperbolicIFSWith.dist_le_mul [PseudoMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) (i : ι) (x y : X) :
    dist (w i x) (w i y) ≤ r * dist x y :=
  (h.2 i).dist_le_mul x y

/-- Monotonicity of `Dynamics.IsHyperbolicIFSWith` in the sub-unit contraction factor. -/
lemma IsHyperbolicIFSWith.weaken [PseudoEMetricSpace X] {r r' : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) (hrr' : r ≤ r') (hr' : r' < 1) :
    IsHyperbolicIFSWith r' w :=
  ⟨hr', fun i ↦ (h.lipschitzWith i).weaken hrr'⟩

/-- Construct `Dynamics.IsHyperbolicIFSWith` on a pseudometric space from a real contraction bound
$\mathrm{dist}(w_i(x), w_i(y)) \le r\, \mathrm{dist}(x, y)$ with $0 \le r < 1$. -/
lemma isHyperbolicIFSWith_of_dist_le [PseudoMetricSpace X] {r : ℝ} {w : ι → X → X}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ i : ι, ∀ x y : X, dist (w i x) (w i y) ≤ r * dist x y) :
    IsHyperbolicIFSWith ⟨r, hr₀⟩ w :=
  ⟨NNReal.coe_lt_one.mp hr₁, fun i ↦ LipschitzWith.of_dist_le_mul (h i)⟩

/-- An indexed iterated function system $w : \iota \to X \to X$ on a pseudo-extended-metric space
$X$ is hyperbolic if it is hyperbolic with some contraction factor $r \in \mathbb{R}_{\ge 0}$,
$r < 1$. -/
def IsHyperbolicIFS [PseudoEMetricSpace X] (w : ι → X → X) : Prop :=
  ∃ r : ℝ≥0, IsHyperbolicIFSWith r w

/-- Definitional equality for `Dynamics.IsHyperbolicIFS`. -/
lemma isHyperbolicIFS_def [PseudoEMetricSpace X] (w : ι → X → X) :
    IsHyperbolicIFS w = ∃ r : ℝ≥0, IsHyperbolicIFSWith r w :=
  rfl

/-- Simp characterization of `Dynamics.IsHyperbolicIFS`. -/
@[simp, grind =]
lemma isHyperbolicIFS_iff [PseudoEMetricSpace X] {w : ι → X → X} :
    IsHyperbolicIFS w ↔ ∃ r : ℝ≥0, IsHyperbolicIFSWith r w :=
  Iff.rfl

/-- An IFS hyperbolic with contraction factor $r$ satisfies `Dynamics.IsHyperbolicIFS`. -/
lemma IsHyperbolicIFSWith.isHyperbolicIFS [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (h : IsHyperbolicIFSWith r w) : IsHyperbolicIFS w :=
  ⟨r, h⟩

/-- Every branch of a hyperbolic IFS is continuous. -/
lemma IsHyperbolicIFS.continuous [PseudoEMetricSpace X] {w : ι → X → X}
    (h : IsHyperbolicIFS w) (i : ι) : Continuous (w i) :=
  let ⟨_, hr⟩ := h
  hr.continuous i

/-- An indexed family of self-maps $w : \iota \to X \to X$ on a pseudometric space $X$ satisfies
the Open Set Condition if there exists a bounded nonempty open set $U \subseteq X$ whose images
$w_i(U)$ are subsets of $U$ and pairwise disjoint. -/
def SatisfiesOSC [PseudoMetricSpace X] (w : ι → X → X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
    (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U))

/-- Definitional equality for `Dynamics.SatisfiesOSC`. -/
lemma satisfiesOSC_def [PseudoMetricSpace X] (w : ι → X → X) :
    SatisfiesOSC w =
      (∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U))) :=
  rfl

/-- Simp characterization of `Dynamics.SatisfiesOSC`. -/
@[simp, grind =]
lemma satisfiesOSC_iff [PseudoMetricSpace X] {w : ι → X → X} :
    SatisfiesOSC w ↔
      ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U)) :=
  Iff.rfl

/-- A self-map $S : X \to X$ on a metric space is a contracting similarity with ratio
$r \in \mathbb{R}$ if $0 < r < 1$ and $\mathrm{dist}(S(x), S(y)) = r\, \mathrm{dist}(x, y)$ for
all $x, y \in X$. -/
def IsContractingSimilarity [MetricSpace X] (r : ℝ) (S : X → X) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y

/-- Definitional equality for `Dynamics.IsContractingSimilarity`. -/
lemma isContractingSimilarity_def [MetricSpace X] (r : ℝ) (S : X → X) :
    IsContractingSimilarity r S =
      (0 < r ∧ r < 1 ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y) :=
  rfl

/-- Simp characterization of `Dynamics.IsContractingSimilarity`. -/
@[simp, grind =]
lemma isContractingSimilarity_iff [MetricSpace X] {r : ℝ} {S : X → X} :
    IsContractingSimilarity r S ↔
      0 < r ∧ r < 1 ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y :=
  Iff.rfl

/-- The similarity ratio $r$ of a contracting similarity is strictly positive. -/
lemma IsContractingSimilarity.pos [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : 0 < r :=
  h.1

/-- The similarity ratio $r$ of a contracting similarity is strictly less than $1$. -/
lemma IsContractingSimilarity.lt_one [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : r < 1 :=
  h.2.1

/-- Exact distance scaling identity $\mathrm{dist}(S(x), S(y)) = r\, \mathrm{dist}(x, y)$ for a
contracting similarity. -/
lemma IsContractingSimilarity.dist_eq [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) (x y : X) : dist (S x) (S y) = r * dist x y :=
  h.2.2 x y

/-- Every contracting similarity with ratio $r$ is $\max(r, 0)$-Lipschitz. -/
lemma IsContractingSimilarity.lipschitzWith [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : LipschitzWith (Real.toNNReal r) S :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.coe_toNNReal r h.pos.le, h.dist_eq x y]

/-- Every contracting similarity with ratio $r$ is strictly contracting with factor
$\max(r, 0) < 1$. -/
lemma IsContractingSimilarity.contractingWith [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : ContractingWith (Real.toNNReal r) S :=
  ⟨Real.toNNReal_lt_one.mpr h.lt_one, h.lipschitzWith⟩

/-- Every contracting similarity is continuous. -/
lemma IsContractingSimilarity.continuous [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : Continuous S :=
  h.lipschitzWith.continuous

/-- Every finite family of contracting similarities with ratios $r_i \in (0, 1)$ satisfies
`Dynamics.IsHyperbolicIFSWith` with contraction factor $\sup_{i \in \iota} \max(r_i, 0) < 1$. -/
theorem isHyperbolicIFSWith_of_isContractingSimilarity [MetricSpace X] [Fintype ι]
    {r : ι → ℝ} {w : ι → X → X}
    (h : ∀ i : ι, IsContractingSimilarity (r i) (w i)) :
    IsHyperbolicIFSWith (Finset.univ.sup fun i ↦ Real.toNNReal (r i)) w :=
  ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
      fun i _ ↦ Real.toNNReal_lt_one.mpr (h i).lt_one,
    fun i ↦ (h i).lipschitzWith.weaken
      (Finset.le_sup (f := fun j ↦ Real.toNNReal (r j)) (Finset.mem_univ i))⟩

/-- Over a finite nonempty index type $\iota$, a family of contracting similarities with ratios
$r_i \in (0, 1)$ is hyperbolic with contraction factor $\max_{i \in \iota} r_i < 1$. -/
theorem isHyperbolicIFSWith_sup'_of_isContractingSimilarity [MetricSpace X] [Fintype ι]
    [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (h : ∀ i : ι, IsContractingSimilarity (r i) (w i)) :
    IsHyperbolicIFSWith (Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty r)) w :=
  ⟨Real.toNNReal_lt_one.mpr
      ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (h i).lt_one),
    fun i ↦ (h i).lipschitzWith.weaken
      (Real.toNNReal_mono (Finset.le_sup' r (Finset.mem_univ i)))⟩

/-- Every finite family of contracting similarities satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_of_isContractingSimilarity [MetricSpace X] [Finite ι]
    {r : ι → ℝ} {w : ι → X → X}
    (h : ∀ i : ι, IsContractingSimilarity (r i) (w i)) :
    IsHyperbolicIFS w := by
  cases nonempty_fintype ι
  exact (isHyperbolicIFSWith_of_isContractingSimilarity h).isHyperbolicIFS

end HyperbolicityOSCAndSimilarities

section ConcreteWitnesses

open Set
open scoped NNReal

/-- Concrete two-map affine IFS on $\mathbb{R}$ with contraction factor $1/2$, defined by
$w_i(x) = \frac{1}{2} x + i$ for $i \in \{0, 1\}$. -/
noncomputable def halfContractionIFS : Fin 2 → ℝ → ℝ :=
  fun (i : Fin 2) (x : ℝ) ↦ (1 / 2 : ℝ) * x + (i : ℝ)

/-- Definitional equality for `Dynamics.halfContractionIFS`. -/
lemma halfContractionIFS_def :
    halfContractionIFS = fun (i : Fin 2) (x : ℝ) ↦ (1 / 2 : ℝ) * x + (i : ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.halfContractionIFS`. -/
@[simp, grind =]
lemma halfContractionIFS_apply (i : Fin 2) (x : ℝ) :
    halfContractionIFS i x = (1 / 2 : ℝ) * x + (i : ℝ) :=
  rfl

/-- Positive witness: each branch of `Dynamics.halfContractionIFS` is a contracting similarity on
$\mathbb{R}$ with ratio $1/2$. -/
theorem isContractingSimilarity_halfContractionIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 2) (halfContractionIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [halfContractionIFS_apply, Real.dist_eq]
  have hsub : (1 / 2 : ℝ) * x + i - (1 / 2 * y + i) = (1 / 2) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- Positive witness: `Dynamics.halfContractionIFS` on $\mathbb{R}$ is hyperbolic with contraction
factor $1/2$. -/
theorem isHyperbolicIFSWith_halfContractionIFS :
    IsHyperbolicIFSWith (1 / 2) halfContractionIFS := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_halfContractionIFS i).dist_eq x y]
  push_cast
  exact le_rfl

/-- Positive witness: `Dynamics.halfContractionIFS` is hyperbolic on $\mathbb{R}$. -/
theorem isHyperbolicIFS_halfContractionIFS : IsHyperbolicIFS halfContractionIFS :=
  isHyperbolicIFSWith_halfContractionIFS.isHyperbolicIFS

/-- Positive witness: `Dynamics.halfContractionIFS` satisfies the Open Set Condition on
$\mathbb{R}$, witnessed by the bounded nonempty open interval $U = (0, 2)$. -/
theorem satisfiesOSC_halfContractionIFS : SatisfiesOSC halfContractionIFS := by
  refine ⟨Ioo (0 : ℝ) 2, isOpen_Ioo, Metric.isBounded_Ioo 0 2,
    nonempty_Ioo.mpr (by norm_num), ?_, ?_⟩
  · intro i
    rintro _ ⟨x, ⟨hx₀, hx₂⟩, rfl⟩
    rw [halfContractionIFS_apply, mem_Ioo]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · norm_num
      constructor <;> linarith
    · norm_num
      constructor <;> linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx₀, hx₂⟩, rfl⟩ ⟨y, ⟨hy₀, hy₂⟩, hxy⟩
    simp only [halfContractionIFS_apply] at hxy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact hij rfl
    · norm_num at hxy
      linarith
    · norm_num at hxy
      linarith
    · exact hij rfl

/-- Concrete two-map identity IFS on $\mathbb{R}$ defined by $u_i(x) = x$. -/
def identityIFS : Fin 2 → ℝ → ℝ :=
  fun _ x ↦ x

/-- Definitional equality for `Dynamics.identityIFS`. -/
lemma identityIFS_def : identityIFS = fun _ x ↦ x :=
  rfl

/-- Pointwise evaluation of `Dynamics.identityIFS`. -/
@[simp, grind =]
lemma identityIFS_apply (i : Fin 2) (x : ℝ) : identityIFS i x = x :=
  rfl

/-- Negative witness: for every $i \in \mathrm{Fin}\,2$ and $r \in \mathbb{R}$, the branch
`Dynamics.identityIFS i` on $\mathbb{R}$ is not a contracting similarity with ratio $r$. -/
theorem not_isContractingSimilarity_identityIFS (i : Fin 2) (r : ℝ) :
    ¬ IsContractingSimilarity r (identityIFS i) := by
  rintro ⟨_, hr₁, hdist⟩
  have h01 := hdist 1 0
  simp only [identityIFS_apply, Real.dist_eq, sub_zero, abs_one, mul_one] at h01
  linarith

/-- Negative witness: for every factor $r \in \mathbb{R}_{\ge 0}$, `Dynamics.identityIFS` on
$\mathbb{R}$ is not hyperbolic with contraction factor $r$. -/
theorem not_isHyperbolicIFSWith_identityIFS (r : ℝ≥0) :
    ¬ IsHyperbolicIFSWith r identityIFS := by
  intro hr
  have hdist := hr.dist_le_mul 0 (1 : ℝ) (0 : ℝ)
  simp only [identityIFS_apply, Real.dist_eq, sub_zero, abs_one, mul_one] at hdist
  exact (NNReal.coe_lt_one.mpr hr.lt_one).not_ge hdist

/-- Negative witness: `Dynamics.identityIFS` on $\mathbb{R}$ is not hyperbolic. -/
theorem not_isHyperbolicIFS_identityIFS : ¬ IsHyperbolicIFS identityIFS :=
  fun ⟨r, hr⟩ ↦ not_isHyperbolicIFSWith_identityIFS r hr

/-- Negative witness: `Dynamics.identityIFS` on $\mathbb{R}$ fails the Open Set Condition. -/
theorem not_satisfiesOSC_identityIFS : ¬ SatisfiesOSC identityIFS := by
  rintro ⟨U, _, _, ⟨u, hu⟩, _, hdisj⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact Set.disjoint_left.mp (hdisj h01) ⟨u, hu, rfl⟩ ⟨u, hu, rfl⟩

/-- Existential positive witness for `Dynamics.IsContractingSimilarity` on $\mathbb{R}$. -/
theorem exists_isContractingSimilarity :
    ∃ (r : ℝ) (S : ℝ → ℝ), IsContractingSimilarity r S :=
  ⟨1 / 2, halfContractionIFS 0, isContractingSimilarity_halfContractionIFS 0⟩

/-- Existential negative witness for `Dynamics.IsContractingSimilarity` on $\mathbb{R}$. -/
theorem exists_not_isContractingSimilarity :
    ∃ (r : ℝ) (S : ℝ → ℝ), ¬ IsContractingSimilarity r S :=
  ⟨1, identityIFS 0, not_isContractingSimilarity_identityIFS 0 1⟩

/-- Existential positive witness for `Dynamics.IsHyperbolicIFSWith` on $\mathbb{R}$. -/
theorem exists_isHyperbolicIFSWith :
    ∃ (r : ℝ≥0) (w : Fin 2 → ℝ → ℝ), IsHyperbolicIFSWith r w :=
  ⟨1 / 2, halfContractionIFS, isHyperbolicIFSWith_halfContractionIFS⟩

/-- Existential negative witness for `Dynamics.IsHyperbolicIFSWith` on $\mathbb{R}$. -/
theorem exists_not_isHyperbolicIFSWith :
    ∃ (r : ℝ≥0) (w : Fin 2 → ℝ → ℝ), ¬ IsHyperbolicIFSWith r w :=
  ⟨1 / 2, identityIFS, not_isHyperbolicIFSWith_identityIFS (1 / 2)⟩

/-- Existential positive witness for `Dynamics.IsHyperbolicIFS` on $\mathbb{R}$. -/
theorem exists_isHyperbolicIFS : ∃ w : Fin 2 → ℝ → ℝ, IsHyperbolicIFS w :=
  ⟨halfContractionIFS, isHyperbolicIFS_halfContractionIFS⟩

/-- Existential negative witness for `Dynamics.IsHyperbolicIFS` on $\mathbb{R}$. -/
theorem exists_not_isHyperbolicIFS : ∃ w : Fin 2 → ℝ → ℝ, ¬ IsHyperbolicIFS w :=
  ⟨identityIFS, not_isHyperbolicIFS_identityIFS⟩

/-- Existential positive witness for `Dynamics.SatisfiesOSC` on $\mathbb{R}$. -/
theorem exists_satisfiesOSC : ∃ w : Fin 2 → ℝ → ℝ, SatisfiesOSC w :=
  ⟨halfContractionIFS, satisfiesOSC_halfContractionIFS⟩

/-- Existential negative witness for `Dynamics.SatisfiesOSC` on $\mathbb{R}$. -/
theorem exists_not_satisfiesOSC : ∃ w : Fin 2 → ℝ → ℝ, ¬ SatisfiesOSC w :=
  ⟨identityIFS, not_satisfiesOSC_identityIFS⟩

end ConcreteWitnesses

section SetHutchinsonOperator

open Set

variable {ι X : Type*}

/-- The set-level Hutchinson union operator $\mathcal{U}_w(B) := \bigcup_{i \in \iota} w_i(B)$
associated with an indexed family of self-maps $w : \iota \to X \to X$. -/
def setHutchinsonOp (w : ι → X → X) (B : Set X) : Set X :=
  ⋃ i : ι, w i '' B

/-- Definitional equality for `Dynamics.setHutchinsonOp`. -/
lemma setHutchinsonOp_def (w : ι → X → X) :
    setHutchinsonOp w = fun B : Set X ↦ ⋃ i : ι, w i '' B :=
  rfl

/-- Evaluation of `Dynamics.setHutchinsonOp` as an indexed union of branch images. -/
@[simp, grind =]
lemma setHutchinsonOp_apply (w : ι → X → X) (B : Set X) :
    setHutchinsonOp w B = ⋃ i : ι, w i '' B :=
  rfl

/-- Membership characterization for `Dynamics.setHutchinsonOp`. -/
@[grind =]
lemma mem_setHutchinsonOp_iff {w : ι → X → X} {B : Set X} {x : X} :
    x ∈ setHutchinsonOp w B ↔ ∃ i : ι, ∃ y ∈ B, w i y = x := by
  simp

/-- Each branch image $w_i(B)$ is contained in `Dynamics.setHutchinsonOp w B`. -/
lemma image_subset_setHutchinsonOp (w : ι → X → X) (B : Set X) (i : ι) :
    w i '' B ⊆ setHutchinsonOp w B :=
  subset_iUnion (fun j ↦ w j '' B) i

/-- Monotonicity of `Dynamics.setHutchinsonOp w` as a self-map on `Set X`. -/
theorem mono_setHutchinsonOp (w : ι → X → X) : Monotone (setHutchinsonOp w) :=
  fun _ _ hAB ↦ iUnion_mono fun _ ↦ image_mono hAB

/-- Pointwise inclusion monotonicity of `Dynamics.setHutchinsonOp`. -/
lemma setHutchinsonOp_mono {w : ι → X → X} {A B : Set X} (hAB : A ⊆ B) :
    setHutchinsonOp w A ⊆ setHutchinsonOp w B :=
  mono_setHutchinsonOp w hAB

/-- If every branch $w_i$ maps $B$ into $B$, then $\mathcal{U}_w(B) \subseteq B$. -/
lemma setHutchinsonOp_subset_of_mapsTo {w : ι → X → X} {B : Set X}
    (hB : ∀ i : ι, MapsTo (w i) B B) :
    setHutchinsonOp w B ⊆ B :=
  iUnion_subset fun i ↦ (hB i).image_subset

end SetHutchinsonOperator

section HutchinsonOperator

open Set TopologicalSpace

variable {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]

/-- For a finite nonempty index type $\iota$ and a family $w : \iota \to X \to X$ of continuous
self-maps on a topological space $X$, the Hutchinson operator $\mathcal{H}_w$ sends each nonempty
compact set $B \in \mathcal{K}(X)$ to the nonempty compact union
$\bigcup_{i \in \iota} w_i(B) \in \mathcal{K}(X)$. -/
def hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) : NonemptyCompacts X where
  carrier := ⋃ i : ι, w i '' (B : Set X)
  isCompact' := isCompact_iUnion fun i ↦ (B.map (w i) (hw i)).isCompact
  nonempty' :=
    let ⟨i₀⟩ := ‹Nonempty ι›
    (B.map (w i₀) (hw i₀)).nonempty.mono (subset_iUnion (fun i ↦ w i '' (B : Set X)) i₀)

/-- Definitional equality for `Dynamics.hutchinsonOp`. -/
lemma hutchinsonOp_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) :
    hutchinsonOp w hw B =
      ⟨⟨⋃ i : ι, w i '' (B : Set X),
          isCompact_iUnion fun i ↦ (B.map (w i) (hw i)).isCompact⟩,
        let ⟨i₀⟩ := ‹Nonempty ι›
        (B.map (w i₀) (hw i₀)).nonempty.mono
          (subset_iUnion (fun i ↦ w i '' (B : Set X)) i₀)⟩ :=
  rfl

/-- Coercion of `Dynamics.hutchinsonOp w hw B` to `Set X` equals $\bigcup_{i \in \iota} w_i(B)$. -/
@[simp, norm_cast, grind =]
lemma coe_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) :
    (hutchinsonOp w hw B : Set X) = ⋃ i : ι, w i '' (B : Set X) :=
  rfl

/-- Agreement between `Dynamics.hutchinsonOp` coerced to `Set X` and
`Dynamics.setHutchinsonOp`. -/
lemma coe_hutchinsonOp_eq_setHutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) :
    (hutchinsonOp w hw B : Set X) = setHutchinsonOp w (B : Set X) :=
  rfl

/-- Membership characterization for `Dynamics.hutchinsonOp`: a point belongs to
$\mathcal{H}_w(B)$ if and only if it lies in $w_i(B)$ for some $i \in \iota$. -/
@[simp, grind =]
lemma mem_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) {x : X} :
    x ∈ hutchinsonOp w hw B ↔ ∃ i : ι, ∃ y ∈ B, w i y = x := by
  simp [← SetLike.mem_coe]

/-- Each branch image `B.map (w i) (hw i)` is contained in `Dynamics.hutchinsonOp w hw B`. -/
lemma map_le_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) (i : ι) :
    B.map (w i) (hw i) ≤ hutchinsonOp w hw B :=
  subset_iUnion (fun j ↦ w j '' (B : Set X)) i

/-- Set-level inclusion of each branch image $w_i(B)$ into `Dynamics.hutchinsonOp w hw B`. -/
lemma image_subset_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (B : NonemptyCompacts X) (i : ι) :
    w i '' (B : Set X) ⊆ (hutchinsonOp w hw B : Set X) :=
  map_le_hutchinsonOp w hw B i

/-- The Hutchinson operator $\mathcal{H}_w$ is monotone on `TopologicalSpace.NonemptyCompacts X`. -/
theorem mono_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    Monotone (hutchinsonOp w hw) :=
  fun _ _ hAB ↦ iUnion_mono fun _ ↦ image_mono hAB

/-- Pointwise monotonicity of `Dynamics.hutchinsonOp`: $A \le B \implies \mathcal{H}_w(A) \le
\mathcal{H}_w(B)$. -/
lemma hutchinsonOp_mono (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    hutchinsonOp w hw A ≤ hutchinsonOp w hw B :=
  mono_hutchinsonOp w hw hAB

/-- If every branch $w_i$ maps $B$ into $B$, then $\mathcal{H}_w(B) \le B$. -/
lemma hutchinsonOp_le_of_mapsTo (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    {B : NonemptyCompacts X} (hB : ∀ i : ι, MapsTo (w i) (B : Set X) (B : Set X)) :
    hutchinsonOp w hw B ≤ B :=
  iUnion_subset fun i ↦ (hB i).image_subset

end HutchinsonOperator

section HutchinsonContraction

open TopologicalSpace Metric
open scoped NNReal

variable {ι X : Type*} [Finite ι] [Nonempty ι]

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$ on an extended metric
space $X$, then `Dynamics.hutchinsonOp` on `TopologicalSpace.NonemptyCompacts X` is $r$-Lipschitz
with respect to the Hausdorff extended metric. -/
theorem lipschitzWith_hutchinsonOp [EMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    LipschitzWith r (hutchinsonOp w hr.continuous) := fun A B ↦
  hausdorffEDist_iUnion_le.trans <|
    iSup_le fun i ↦ NonemptyCompacts.lipschitzWith_map (hr.lipschitzWith i) A B

/-- Hausdorff distance contraction bound for `Dynamics.hutchinsonOp` under
`Dynamics.IsHyperbolicIFSWith` on a metric space. -/
theorem dist_hutchinsonOp_le [MetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    (A B : NonemptyCompacts X) :
    dist (hutchinsonOp w hr.continuous A) (hutchinsonOp w hr.continuous B) ≤ r * dist A B :=
  (lipschitzWith_hutchinsonOp hr).dist_le_mul A B

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$ on an extended metric
space $X$, then `Dynamics.hutchinsonOp` on `TopologicalSpace.NonemptyCompacts X` is a strict
contraction with factor $r$. -/
theorem contractingWith_hutchinsonOp [EMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    ContractingWith r (hutchinsonOp w hr.continuous) :=
  ⟨hr.lt_one, lipschitzWith_hutchinsonOp hr⟩

end HutchinsonContraction

section HutchinsonAttractor

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- The unique nonempty compact attractor of an IFS $w : \iota \to X \to X$ satisfying
`Dynamics.IsHyperbolicIFSWith r w` on a nonempty complete metric space $X$, defined as the Banach
fixed point of `Dynamics.hutchinsonOp`. -/
noncomputable def IsHyperbolicIFSWith.attractor {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) : NonemptyCompacts X :=
  ContractingWith.fixedPoint (hutchinsonOp w hr.continuous) (contractingWith_hutchinsonOp hr)

/-- Definitional equality for `Dynamics.IsHyperbolicIFSWith.attractor`. -/
lemma IsHyperbolicIFSWith.attractor_def {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) :
    hr.attractor =
      ContractingWith.fixedPoint (hutchinsonOp w hr.continuous)
        (contractingWith_hutchinsonOp hr) :=
  rfl

/-- The unique nonempty compact attractor of a hyperbolic IFS $w : \iota \to X \to X$ on a nonempty
complete metric space $X$. -/
noncomputable def IsHyperbolicIFS.attractor {w : ι → X → X}
    (hw : IsHyperbolicIFS w) : NonemptyCompacts X :=
  hw.choose_spec.attractor

/-- Definitional equality for `Dynamics.IsHyperbolicIFS.attractor`. -/
lemma IsHyperbolicIFS.attractor_def {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    hw.attractor = hw.choose_spec.attractor :=
  rfl

/-- Independence of `Dynamics.IsHyperbolicIFSWith.attractor` from the chosen contraction factor
$r < 1$. -/
theorem IsHyperbolicIFSWith.attractor_eq_attractor {r₁ r₂ : ℝ≥0} {w : ι → X → X}
    (hr₁ : IsHyperbolicIFSWith r₁ w) (hr₂ : IsHyperbolicIFSWith r₂ w) :
    hr₁.attractor = hr₂.attractor :=
  ContractingWith.fixedPoint_unique (contractingWith_hutchinsonOp hr₂)
    (ContractingWith.fixedPoint_isFixedPt (contractingWith_hutchinsonOp hr₁))

/-- Agreement between `Dynamics.IsHyperbolicIFSWith.attractor` and
`Dynamics.IsHyperbolicIFS.attractor` (hence independent of $r < 1$). -/
@[simp, grind =]
theorem IsHyperbolicIFSWith.attractor_eq {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) :
    hr.attractor = hr.isHyperbolicIFS.attractor :=
  hr.attractor_eq_attractor hr.isHyperbolicIFS.choose_spec

/-- The attractor `hw.attractor` is a fixed point of `Dynamics.hutchinsonOp`. -/
@[simp, grind =]
theorem hutchinsonOp_attractor {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    hutchinsonOp w hw.continuous hw.attractor = hw.attractor :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_hutchinsonOp hw.choose_spec)

/-- Set-level self-similarity of the attractor: $\bigcup_{i \in \iota} w_i(G) = G$. -/
@[simp]
theorem iUnion_image_attractor {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    (⋃ i : ι, w i '' (hw.attractor : Set X)) = (hw.attractor : Set X) :=
  congr_arg SetLike.coe (hutchinsonOp_attractor hw)

/-- Each branch image `hw.attractor.map (w i) (hw.continuous i)` is contained in `hw.attractor`. -/
lemma map_attractor_le {w : ι → X → X} (hw : IsHyperbolicIFS w) (i : ι) :
    hw.attractor.map (w i) (hw.continuous i) ≤ hw.attractor := by
  simpa only [hutchinsonOp_attractor hw] using map_le_hutchinsonOp w hw.continuous hw.attractor i

/-- Set-level branch invariance of the attractor: $w_i(G) \subseteq G$ for every $i \in \iota$. -/
lemma image_attractor_subset {w : ι → X → X} (hw : IsHyperbolicIFS w) (i : ι) :
    w i '' (hw.attractor : Set X) ⊆ (hw.attractor : Set X) :=
  map_attractor_le hw i

/-- Any nonempty compact set $B \in \mathcal{K}(X)$ satisfying $\bigcup_{i \in \iota} w_i(B) = B$
coincides with `hw.attractor`. -/
theorem eq_attractor_of_iUnion_image_eq {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {B : NonemptyCompacts X} (hB : (⋃ i : ι, w i '' (B : Set X)) = (B : Set X)) :
    B = hw.attractor :=
  ContractingWith.fixedPoint_unique (contractingWith_hutchinsonOp hw.choose_spec)
    (NonemptyCompacts.ext hB)

/-- Hutchinson–Barnsley existence and uniqueness: for a finite nonempty hyperbolic IFS $w$ on a
nonempty complete metric space $X$, there exists a unique $G \in \mathcal{K}(X)$ such that
$\mathcal{H}_w(G) = G$. -/
theorem existsUnique_fixedPoint_hutchinsonOp {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    ∃! G : NonemptyCompacts X, hutchinsonOp w hw.continuous G = G :=
  ⟨hw.attractor, hutchinsonOp_attractor hw, fun _ hG ↦
    ContractingWith.fixedPoint_unique (contractingWith_hutchinsonOp hw.choose_spec) hG⟩

/-- For every initial nonempty compact set $B_0 \in \mathcal{K}(X)$, the Hutchinson iterates
$\mathcal{H}_w^{[n]}(B_0)$ converge in the Hausdorff metric to `hw.attractor`. -/
theorem tendsto_iterate_hutchinsonOp {w : ι → X → X} (hw : IsHyperbolicIFS w)
    (B₀ : NonemptyCompacts X) :
    Tendsto (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B₀) atTop (𝓝 hw.attractor) :=
  ContractingWith.tendsto_iterate_fixedPoint (contractingWith_hutchinsonOp hw.choose_spec) B₀

/-- Geometric Hausdorff convergence bound $d_{\mathrm{H}}(\mathcal{H}_w^{[n]}(B_0), G) \le r^n
d_{\mathrm{H}}(B_0, G)$ for an IFS hyperbolic with contraction factor $r < 1$. -/
theorem dist_iterate_hutchinsonOp_attractor_le {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) (B₀ : NonemptyCompacts X) (n : ℕ) :
    dist ((hutchinsonOp w hr.continuous)^[n] B₀) hr.attractor ≤
      (r : ℝ) ^ n * dist B₀ hr.attractor := by
  have hfix : (hutchinsonOp w hr.continuous)^[n] hr.attractor = hr.attractor :=
    Function.IsFixedPt.iterate
      (ContractingWith.fixedPoint_isFixedPt (contractingWith_hutchinsonOp hr)) n
  simpa only [hfix, NNReal.coe_pow] using
    ((lipschitzWith_hutchinsonOp hr).iterate n).dist_le_mul B₀ hr.attractor

/-- If $S \subseteq X$ is a nonempty closed set mapped into itself by every branch $w_i$
($i \in \iota$), then the attractor `hw.attractor` is contained in $S$. -/
theorem attractor_subset_of_mapsTo {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hmaps : ∀ i : ι, MapsTo (w i) S S) :
    (hw.attractor : Set X) ⊆ S := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let B₀ : NonemptyCompacts X := {x₀}
  have hiter : ∀ n : ℕ, ((hutchinsonOp w hw.continuous)^[n] B₀ : Set X) ⊆ S := by
    intro n
    induction n with
    | zero => simpa [B₀] using hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', coe_hutchinsonOp]
      exact iUnion_subset fun i ↦ (image_mono ih).trans (hmaps i).image_subset
  intro x hx
  rw [mem_iff_infEDist_zero_of_closed hS_closed]
  have htend0 :
      Tendsto (fun n ↦ edist ((hutchinsonOp w hw.continuous)^[n] B₀) hw.attractor)
        atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp (tendsto_iterate_hutchinsonOp hw B₀) ε hε).mono fun _ hn ↦ hn.le
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq, hausdorffEDist_comm]
  exact (infEDist_anti (hiter n)).trans (infEDist_le_hausdorffEDist_of_mem hx)

/-- Any nonempty compact set $B \in \mathcal{K}(X)$ satisfying $\mathcal{H}_w(B) \le B$ contains
the attractor `hw.attractor`. -/
theorem attractor_le_of_hutchinsonOp_le {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {B : NonemptyCompacts X} (hB : hutchinsonOp w hw.continuous B ≤ B) :
    hw.attractor ≤ B :=
  attractor_subset_of_mapsTo hw B.isCompact.isClosed B.nonempty fun i _ hx ↦
    hB (image_subset_hutchinsonOp w hw.continuous B i (mem_image_of_mem (w i) hx))

/-- Homeomorphic attractor lifting: if $e : Y \simeq_t X$ is a homeomorphism from a topological
space $Y$ onto a nonempty complete metric space $X$, $K \in \mathcal{K}(Y)$ satisfies
$\bigcup_{i \in \iota} g_i(K) = K$, and $w : \iota \to X \to X$ is a hyperbolic IFS on $X$
semi-conjugate to $g : \iota \to Y \to Y$ via $w_i(u) = e(g_i(e^{-1}(u)))$, then
`K.map e e.continuous` equals `hw.attractor`. -/
theorem map_homeomorph_attractor_eq {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ X) {K : NonemptyCompacts Y} {g : ι → Y → Y}
    (hK : (⋃ i : ι, g i '' (K : Set Y)) = (K : Set Y))
    {w : ι → X → X} (hw_conj : ∀ i u, w i u = e (g i (e.symm u)))
    (hw : IsHyperbolicIFS w) :
    K.map e e.continuous = hw.attractor := by
  refine eq_attractor_of_iUnion_image_eq hw ?_
  have hstep : ∀ i : ι, w i '' (e '' (K : Set Y)) = e '' (g i '' (K : Set Y)) := fun i ↦ by
    simp only [image_image, hw_conj, e.symm_apply_apply]
  simp_rw [NonemptyCompacts.coe_map, hstep, ← image_iUnion, hK]

/-- Homeomorphic attractor projection: under the hypotheses of
`Dynamics.map_homeomorph_attractor_eq`, applying $e^{-1}$ to `hw.attractor` recovers the compact
invariant set $K \subseteq Y$. -/
theorem symm_image_attractor_eq {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ X) {K : NonemptyCompacts Y} {g : ι → Y → Y}
    (hK : (⋃ i : ι, g i '' (K : Set Y)) = (K : Set Y))
    {w : ι → X → X} (hw_conj : ∀ i u, w i u = e (g i (e.symm u)))
    (hw : IsHyperbolicIFS w) :
    e.symm '' (hw.attractor : Set X) = (K : Set Y) := by
  rw [← congr_arg (fun B : NonemptyCompacts X ↦ (B : Set X))
      (map_homeomorph_attractor_eq e hK hw_conj hw),
    NonemptyCompacts.coe_map, image_image]
  simp only [e.symm_apply_apply, image_id']

end HutchinsonAttractor

end Dynamics
