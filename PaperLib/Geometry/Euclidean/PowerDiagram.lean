module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Power Diagrams, Radical Half-Spaces, and Lloyd's Alternating Minimization

Laguerre power diagrams, polyhedral radical half-space convexity, the Huygens--Steiner
second-moment decomposition, lexicographic Laguerre partitions, and quantitative quadratic descent
of Lloyd's alternating minimization in the `Metric` and `EuclideanGeometry.Sphere` namespaces.

## Main declarations

- `Metric.laguerrePower`, `Metric.powerCell`, `Metric.openPowerCell`: Laguerre power and power
  diagram cells in a pseudometric space.
- `Metric.powerHalfSpace`, `Metric.openPowerHalfSpace`: closed and open radical half-spaces.
- `Metric.cellCentroid`, `Metric.laguerreDistortion`, `Metric.lexLaguerreCell`,
  `Metric.marginalLaguerreEnergy`, `Metric.lloydStep`, `Metric.IsCentroidalLaguerreConfig`: Borel
  cell centroid, Laguerre distortion, lexicographic Laguerre partition, marginal Laguerre energy,
  Lloyd's update map, and centroidality predicate.
- `EuclideanGeometry.Sphere.laguerrePower_center_radius_sq`,
  `Metric.powerCell_const_eq_voronoiCell`, `Metric.powerCell_eq_iInter_powerHalfSpace`,
  `Metric.convex_powerCell`: sphere-power and Voronoi bridges and polyhedral convexity.
- `Metric.setIntegral_norm_sub_sq_eq_cellCentroid`,
  `Metric.marginalLaguerreEnergy_le_laguerreDistortion`,
  `Metric.marginalLaguerreEnergy_lloydStep_add_sq_le`,
  `Metric.lloydStep_eq_of_marginalLaguerreEnergy_eq`,
  `Metric.marginalLaguerreEnergy_lloydStep_twoPointSymmetricDirac_lt`: Huygens--Steiner identity,
  partition optimality, quantitative quadratic Lloyd descent, stationarity, and strict-descent
  witness $0 < 1$ on $\mathbb{R}$.

## References

* Solal Martin, Emilie Chouzenoux, Victor Elvira, *A novel sequential method for building upper
  and lower bounds of moments of distributions*, arXiv:2512.01761 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Laguerre Power, Power Cells, and Metric Tessellation Properties -/

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The Laguerre power $\pi_{\mathrm{Lag}}(s, w; x) = d(x, s)^2 - w$ of a point $x \in X$ with
respect to a site $s \in X$ and real weight $w \in \mathbb{R}$ in a pseudometric space. -/
def laguerrePower (s : X) (w : ℝ) (x : X) : ℝ := dist x s ^ 2 - w

/-- Definitional unfolding of `Metric.laguerrePower`. -/
lemma laguerrePower_def (s : X) (w : ℝ) (x : X) :
    laguerrePower s w x = dist x s ^ 2 - w := by rfl

/-- Evaluating the Laguerre power of a site `s` at `s` itself gives `-w`. -/
@[simp, grind =]
lemma laguerrePower_self (s : X) (w : ℝ) : laguerrePower s w s = -w := by simp [laguerrePower_def]

/-- With zero weight, the Laguerre power reduces to the squared distance `dist x s ^ 2`. -/
@[simp, grind =]
lemma laguerrePower_zero (s x : X) : laguerrePower s 0 x = dist x s ^ 2 := sub_zero _

/-- Shifting a site's weight by $c$ subtracts $c$ from its Laguerre power. -/
lemma laguerrePower_add_right (s : X) (w c : ℝ) (x : X) :
    laguerrePower s (w + c) x = laguerrePower s w x - c := by
  rw [laguerrePower_def, laguerrePower_def, sub_sub]

/-- Continuity of `Metric.laguerrePower s w` in the evaluation point. -/
lemma continuous_laguerrePower (s : X) (w : ℝ) : Continuous (laguerrePower s w) :=
  ((continuous_id.dist continuous_const).pow 2).sub continuous_const

/-- The closed power cell $\mathrm{Pow}(s, w, i)$ of index $i \in \iota$ for sites $s : \iota \to X$
and weights $w : \iota \to \mathbb{R}$, consisting of all $x \in X$ minimizing
`laguerrePower (s j) (w j) x` at $j = i$. -/
def powerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) : Set X :=
  {x | ∀ j : ι, laguerrePower (s i) (w i) x ≤ laguerrePower (s j) (w j) x}

/-- Definitional set-builder unfolding of `Metric.powerCell`. -/
lemma powerCell_def {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) :
    powerCell s w i =
      {x | ∀ j : ι, laguerrePower (s i) (w i) x ≤ laguerrePower (s j) (w j) x} := by rfl

/-- Membership characterization of `Metric.powerCell`. -/
@[simp, grind =]
lemma mem_powerCell_iff {ι : Type*} {s : ι → X} {w : ι → ℝ} {i : ι} {x : X} :
    x ∈ powerCell s w i ↔
      ∀ j : ι, laguerrePower (s i) (w i) x ≤ laguerrePower (s j) (w j) x := Iff.rfl

/-- The open power cell $\mathrm{Pow}^\circ(s, w, i)$ of index $i \in \iota$ for sites
$s : \iota \to X$ and weights $w : \iota \to \mathbb{R}$, consisting of all $x \in X$ whose
Laguerre power at $i$ is strictly smaller than at every $j \ne i$. -/
def openPowerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) : Set X :=
  {x | ∀ j : ι, j ≠ i → laguerrePower (s i) (w i) x < laguerrePower (s j) (w j) x}

/-- Definitional set-builder unfolding of `Metric.openPowerCell`. -/
lemma openPowerCell_def {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) :
    openPowerCell s w i =
      {x | ∀ j : ι, j ≠ i → laguerrePower (s i) (w i) x < laguerrePower (s j) (w j) x} := by rfl

/-- Membership characterization of `Metric.openPowerCell`. -/
@[simp, grind =]
lemma mem_openPowerCell_iff {ι : Type*} {s : ι → X} {w : ι → ℝ} {i : ι} {x : X} :
    x ∈ openPowerCell s w i ↔
      ∀ j : ι, j ≠ i → laguerrePower (s i) (w i) x < laguerrePower (s j) (w j) x := Iff.rfl

/-- Every open power cell is contained in the corresponding closed power cell. -/
lemma openPowerCell_subset_powerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) :
    openPowerCell s w i ⊆ powerCell s w i := fun _ hx j ↦
  (eq_or_ne j i).elim (fun hji ↦ hji ▸ le_rfl) fun hji ↦ (hx j hji).le

/-- Adding a common constant $c$ to all weights leaves every closed power cell unchanged. -/
@[simp]
theorem powerCell_add_const {ι : Type*} (s : ι → X) (w : ι → ℝ) (c : ℝ) (i : ι) :
    powerCell s (fun j ↦ w j + c) i = powerCell s w i := by
  ext; simp only [mem_powerCell_iff, laguerrePower_add_right, sub_le_sub_iff_right]

/-- Adding a common constant $c$ to all weights leaves every open power cell unchanged. -/
@[simp]
theorem openPowerCell_add_const {ι : Type*} (s : ι → X) (w : ι → ℝ) (c : ℝ) (i : ι) :
    openPowerCell s (fun j ↦ w j + c) i = openPowerCell s w i := by
  ext; simp only [mem_openPowerCell_iff, laguerrePower_add_right, sub_lt_sub_iff_right]

/-- Open power cells of distinct indices $i \ne j$ are disjoint. -/
theorem disjoint_openPowerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    Disjoint (openPowerCell s w i) (openPowerCell s w j) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦ ((hxi j hij.symm).trans (hxj i hij)).false

/-- Every constant-weight closed power cell coincides with the unweighted closed Voronoi cell of
$s_i$ relative to `Set.range s`. -/
theorem powerCell_const_eq_voronoiCell {ι : Type*} (s : ι → X) (c : ℝ) (i : ι) :
    powerCell s (fun _ ↦ c) i = voronoiCell (Set.range s) (s i) := by
  ext x
  simp only [mem_powerCell_iff, mem_voronoiCell_iff, Set.forall_mem_range, laguerrePower_def,
    sub_le_sub_iff_right, sq_le_sq₀ dist_nonneg dist_nonneg]

/-- Zero-weight closed power cells coincide with unweighted closed Voronoi cells. -/
theorem powerCell_zero_eq_voronoiCell {ι : Type*} (s : ι → X) (i : ι) :
    powerCell s 0 i = voronoiCell (Set.range s) (s i) := powerCell_const_eq_voronoiCell s 0 i

/-- For an injective site family $s$, every constant-weight open power cell coincides with the
unweighted open Voronoi cell of $s_i$ relative to `Set.range s`. -/
theorem openPowerCell_const_eq_openVoronoiCell {ι : Type*} {s : ι → X} (hs : Function.Injective s)
    (c : ℝ) (i : ι) :
    openPowerCell s (fun _ ↦ c) i = openVoronoiCell (Set.range s) (s i) := by
  ext x
  simp only [mem_openPowerCell_iff, mem_openVoronoiCell_iff, Set.forall_mem_range, hs.ne_iff,
    laguerrePower_def, sub_lt_sub_iff_right, sq_lt_sq₀ dist_nonneg dist_nonneg]

/-- For an injective site family $s$, zero-weight open power cells coincide with unweighted open
Voronoi cells. -/
theorem openPowerCell_zero_eq_openVoronoiCell {ι : Type*} {s : ι → X} (hs : Function.Injective s)
    (i : ι) :
    openPowerCell s 0 i = openVoronoiCell (Set.range s) (s i) :=
  openPowerCell_const_eq_openVoronoiCell hs 0 i

/-- When the index type $\iota$ is finite and nonempty, the closed power cells cover the entire
space $X$. -/
theorem iUnion_powerCell {ι : Type*} [Finite ι] [Nonempty ι] (s : ι → X) (w : ι → ℝ) :
    ⋃ i : ι, powerCell s w i = Set.univ := by
  cases nonempty_fintype ι
  ext x
  simp only [Set.mem_iUnion, mem_powerCell_iff, Set.mem_univ, iff_true]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j : ι ↦ laguerrePower (s j) (w j) x) Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Every closed power cell in a pseudometric space is topologically closed. -/
theorem isClosed_powerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) :
    IsClosed (powerCell s w i) := by
  have heq : powerCell s w i =
      ⋂ j : ι, {x | laguerrePower (s i) (w i) x ≤ laguerrePower (s j) (w j) x} := by ext; simp
  exact heq ▸ isClosed_iInter fun j ↦
    isClosed_le (continuous_laguerrePower (s i) (w i)) (continuous_laguerrePower (s j) (w j))

/-- Over a finite index type $\iota$, every open power cell in a pseudometric space is
topologically open. -/
theorem isOpen_openPowerCell {ι : Type*} [Finite ι] (s : ι → X) (w : ι → ℝ) (i : ι) :
    IsOpen (openPowerCell s w i) := by
  have heq : openPowerCell s w i =
      ⋂ j ∈ ({j : ι | j ≠ i} : Set ι),
        {x | laguerrePower (s i) (w i) x < laguerrePower (s j) (w j) x} := by
    ext x
    simp only [mem_openPowerCell_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (Set.toFinite _).isOpen_biInter fun j _ ↦
    isOpen_lt (continuous_laguerrePower (s i) (w i)) (continuous_laguerrePower (s j) (w j))

/-- The lexicographic Laguerre cell
$T^{\mathrm{Lag}}_i(s, w) = \mathrm{Pow}(s, w, i) \setminus \bigcup_{j < i} \mathrm{Pow}(s, w, j)$
breaking power-diagram ties in favor of the smallest index in `Fin k`. -/
def lexLaguerreCell {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) (i : Fin k) : Set X :=
  powerCell s w i \ ⋃ j < i, powerCell s w j

/-- Definitional set-difference unfolding of `Metric.lexLaguerreCell`. -/
lemma lexLaguerreCell_def {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) (i : Fin k) :
    lexLaguerreCell s w i = powerCell s w i \ ⋃ j < i, powerCell s w j := by rfl

/-- Membership characterization of `Metric.lexLaguerreCell`. -/
@[simp, grind =]
lemma mem_lexLaguerreCell_iff {k : ℕ} {s : Fin k → X} {w : Fin k → ℝ} {i : Fin k} {x : X} :
    x ∈ lexLaguerreCell s w i ↔
      x ∈ powerCell s w i ∧ ∀ j : Fin k, j < i → x ∉ powerCell s w j := by
  simp [lexLaguerreCell_def]

/-- Every lexicographic Laguerre cell is contained in the corresponding closed power cell. -/
lemma lexLaguerreCell_subset_powerCell {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) (i : Fin k) :
    lexLaguerreCell s w i ⊆ powerCell s w i := Set.sdiff_subset

/-- Lexicographic Laguerre cells of distinct indices in `Fin k` are pairwise disjoint. -/
theorem pairwise_disjoint_lexLaguerreCell {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) :
    Pairwise (Disjoint on lexLaguerreCell s w) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      (mem_lexLaguerreCell_iff.mp hxj).2 i hlt (mem_lexLaguerreCell_iff.mp hxi).1
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      (mem_lexLaguerreCell_iff.mp hxi).2 j hgt (mem_lexLaguerreCell_iff.mp hxj).1

/-- For $k \ge 1$, the lexicographic Laguerre cells partition the entire space $X$. -/
theorem iUnion_lexLaguerreCell {k : ℕ} [NeZero k] (s : Fin k → X) (w : Fin k → ℝ) :
    ⋃ i : Fin k, lexLaguerreCell s w i = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, mem_lexLaguerreCell_iff, Set.mem_univ, iff_true]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, x ∈ powerCell s w i :=
    Set.mem_iUnion.mp ((iUnion_powerCell s w).symm ▸ Set.mem_univ x)
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x ∈ powerCell s w i
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hxj ↦ ?_⟩
  exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))

/-- On `lexLaguerreCell s w i`, the $i$-th Laguerre power equals the pointwise minimum of the
Laguerre powers across `Fin k`. -/
theorem laguerrePower_eq_inf_of_mem_lexLaguerreCell {k : ℕ} [NeZero k] {s : Fin k → X}
    {w : Fin k → ℝ} {i : Fin k} {x : X} (hx : x ∈ lexLaguerreCell s w i) :
    laguerrePower (s i) (w i) x =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ laguerrePower (s j) (w j) x) := by
  have hpow : x ∈ powerCell s w i := lexLaguerreCell_subset_powerCell s w i hx
  refine le_antisymm ?_ (Finset.inf'_le (fun j ↦ laguerrePower (s j) (w j) x) (Finset.mem_univ i))
  exact (Finset.le_inf'_iff Finset.univ_nonempty (fun j ↦ laguerrePower (s j) (w j) x)).mpr
    fun j _ ↦ mem_powerCell_iff.mp hpow j

end PseudoMetricSpace

end Metric

/-! ### Classical Sphere-Power Bridge in Euclidean Affine Spaces -/

namespace EuclideanGeometry.Sphere

/-- For any sphere $S(c, r)$ in a metric space $P$, the Laguerre power at center $S.\mathrm{center}$
and weight $S.\mathrm{radius}^2$ agrees identically with the classical sphere power `S.power`. -/
@[simp, grind =]
theorem laguerrePower_center_radius_sq {P : Type*} [MetricSpace P] (S : Sphere P) (x : P) :
    Metric.laguerrePower S.center (S.radius ^ 2) x = S.power x := by rfl

end EuclideanGeometry.Sphere

/-! ### Radical Half-Spaces and Polyhedral Convexity in Real Inner Product Spaces -/

namespace Metric

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Norm-squared formula for `Metric.laguerrePower` on a normed additive group. -/
lemma laguerrePower_eq_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E] (s : E) (w : ℝ) (x : E) :
    laguerrePower s w x = ‖x - s‖ ^ 2 - w := by rw [laguerrePower_def, dist_eq_norm]

/-- Algebraic identity for the difference of two Laguerre powers in a real inner product space:
$(\|x - p\|^2 - w_p) - (\|x - q\|^2 - w_q) =
2\langle q - p, x \rangle + (\|p\|^2 - \|q\|^2 - w_p + w_q)$. -/
theorem laguerrePower_sub_laguerrePower (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) (x : V) :
    (‖x - p‖ ^ 2 - w_p) - (‖x - q‖ ^ 2 - w_q) =
      2 * ⟪q - p, x⟫ + (‖p‖ ^ 2 - ‖q‖ ^ 2 - w_p + w_q) := by
  rw [norm_sub_sq_real x p, norm_sub_sq_real x q, inner_sub_left, real_inner_comm q x,
    real_inner_comm p x]
  ring

/-- The closed radical (power) half-space
$H_{\mathrm{pow}}(p, w_p; q, w_q) =
\{x \in V \mid 2\langle q - p, x \rangle \le \|q\|^2 - \|p\|^2 + w_p - w_q\}$. -/
def powerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) : Set V :=
  {x | 2 * ⟪q - p, x⟫ ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q}

/-- Definitional set-builder unfolding of `Metric.powerHalfSpace`. -/
lemma powerHalfSpace_def (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    powerHalfSpace p w_p q w_q =
      {x | 2 * ⟪q - p, x⟫ ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q} := by rfl

/-- Membership characterization of `Metric.powerHalfSpace`. -/
@[simp, grind =]
lemma mem_powerHalfSpace_iff {p : V} {w_p : ℝ} {q : V} {w_q : ℝ} {x : V} :
    x ∈ powerHalfSpace p w_p q w_q ↔
      2 * ⟪q - p, x⟫ ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q := Iff.rfl

/-- The closed radical half-space of a weighted site `(p, w)` against itself is `Set.univ`. -/
@[simp, grind =]
lemma powerHalfSpace_self (p : V) (w : ℝ) : powerHalfSpace p w p w = Set.univ := by ext; simp

/-- The open radical (power) half-space
$\{x \in V \mid 2\langle q - p, x \rangle < \|q\|^2 - \|p\|^2 + w_p - w_q\}$. -/
def openPowerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) : Set V :=
  {x | 2 * ⟪q - p, x⟫ < ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q}

/-- Definitional set-builder unfolding of `Metric.openPowerHalfSpace`. -/
lemma openPowerHalfSpace_def (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    openPowerHalfSpace p w_p q w_q =
      {x | 2 * ⟪q - p, x⟫ < ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q} := by rfl

/-- Membership characterization of `Metric.openPowerHalfSpace`. -/
@[simp, grind =]
lemma mem_openPowerHalfSpace_iff {p : V} {w_p : ℝ} {q : V} {w_q : ℝ} {x : V} :
    x ∈ openPowerHalfSpace p w_p q w_q ↔
      2 * ⟪q - p, x⟫ < ‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q := Iff.rfl

/-- The open radical half-space of a weighted site `(p, w)` against itself is empty. -/
@[simp, grind =]
lemma openPowerHalfSpace_self (p : V) (w : ℝ) : openPowerHalfSpace p w p w = ∅ := by ext; simp

/-- Every open radical half-space is contained in the corresponding closed radical half-space. -/
lemma openPowerHalfSpace_subset_powerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    openPowerHalfSpace p w_p q w_q ⊆ powerHalfSpace p w_p q w_q :=
  fun _ hx ↦ mem_powerHalfSpace_iff.mpr (mem_openPowerHalfSpace_iff.mp hx).le

/-- Non-strict Laguerre power comparison is equivalent to membership in `Metric.powerHalfSpace`. -/
theorem laguerrePower_le_iff_mem_powerHalfSpace {p : V} {w_p : ℝ} {q : V} {w_q : ℝ} {x : V} :
    laguerrePower p w_p x ≤ laguerrePower q w_q x ↔ x ∈ powerHalfSpace p w_p q w_q := by
  rw [laguerrePower_eq_norm_sub_sq, laguerrePower_eq_norm_sub_sq, mem_powerHalfSpace_iff]
  have := laguerrePower_sub_laguerrePower p w_p q w_q x; constructor <;> intro <;> linarith

/-- Strict Laguerre power comparison is equivalent to membership in `Metric.openPowerHalfSpace`. -/
theorem laguerrePower_lt_iff_mem_openPowerHalfSpace {p : V} {w_p : ℝ} {q : V} {w_q : ℝ} {x : V} :
    laguerrePower p w_p x < laguerrePower q w_q x ↔ x ∈ openPowerHalfSpace p w_p q w_q := by
  rw [laguerrePower_eq_norm_sub_sq, laguerrePower_eq_norm_sub_sq, mem_openPowerHalfSpace_iff]
  have := laguerrePower_sub_laguerrePower p w_p q w_q x; constructor <;> intro <;> linarith

/-- At equal weights, the closed radical half-space reduces to the unweighted closed bisector
half-space `Metric.bisectorHalfSpace`. -/
theorem powerHalfSpace_const_eq_bisectorHalfSpace (p q : V) (c : ℝ) :
    powerHalfSpace p c q c = bisectorHalfSpace p q := by
  ext; rw [mem_powerHalfSpace_iff, mem_bisectorHalfSpace_iff, real_inner_comm]; ring_nf

/-- At zero weights, `Metric.powerHalfSpace` coincides with `Metric.bisectorHalfSpace`. -/
theorem powerHalfSpace_zero_eq_bisectorHalfSpace (p q : V) :
    powerHalfSpace p 0 q 0 = bisectorHalfSpace p q :=
  powerHalfSpace_const_eq_bisectorHalfSpace p q 0

/-- At zero weights, `Metric.openPowerHalfSpace` equals `Metric.openBisectorHalfSpace`. -/
theorem openPowerHalfSpace_zero_eq_openBisectorHalfSpace (p q : V) :
    openPowerHalfSpace p 0 q 0 = openBisectorHalfSpace p q := by
  ext; rw [mem_openPowerHalfSpace_iff, mem_openBisectorHalfSpace_iff, real_inner_comm]; ring_nf

/-- Every closed radical half-space in a real inner product space is topologically closed. -/
theorem isClosed_powerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    IsClosed (powerHalfSpace p w_p q w_q) :=
  isClosed_le (continuous_const.mul (continuous_const.inner continuous_id)) continuous_const

/-- Every open radical half-space in a real inner product space is topologically open. -/
theorem isOpen_openPowerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    IsOpen (openPowerHalfSpace p w_p q w_q) :=
  isOpen_lt (continuous_const.mul (continuous_const.inner continuous_id)) continuous_const

/-- Every closed radical half-space in a real inner product space is convex. -/
theorem convex_powerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    Convex ℝ (powerHalfSpace p w_p q w_q) :=
  convex_halfSpace_le ((2 : ℝ) • (innerSL ℝ (q - p)).toLinearMap).isLinear
    (‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q)

/-- Every open radical half-space in a real inner product space is convex. -/
theorem convex_openPowerHalfSpace (p : V) (w_p : ℝ) (q : V) (w_q : ℝ) :
    Convex ℝ (openPowerHalfSpace p w_p q w_q) :=
  convex_halfSpace_lt ((2 : ℝ) • (innerSL ℝ (q - p)).toLinearMap).isLinear
    (‖q‖ ^ 2 - ‖p‖ ^ 2 + w_p - w_q)

/-- Every closed power cell is the intersection of `powerHalfSpace (s i) (w i) (s j) (w j)`. -/
theorem powerCell_eq_iInter_powerHalfSpace {ι : Type*} (s : ι → V) (w : ι → ℝ) (i : ι) :
    powerCell s w i = ⋂ j : ι, powerHalfSpace (s i) (w i) (s j) (w j) := by
  ext; simp only [mem_powerCell_iff, Set.mem_iInter, laguerrePower_le_iff_mem_powerHalfSpace]

/-- Every open power cell is the intersection of `openPowerHalfSpace` over $j \ne i$. -/
theorem openPowerCell_eq_biInter_openPowerHalfSpace {ι : Type*} (s : ι → V) (w : ι → ℝ) (i : ι) :
    openPowerCell s w i = ⋂ (j : ι) (_ : j ≠ i), openPowerHalfSpace (s i) (w i) (s j) (w j) := by
  ext x
  simp only [mem_openPowerCell_iff, Set.mem_iInter, laguerrePower_lt_iff_mem_openPowerHalfSpace]

/-- Every closed power cell in a real inner product space is convex. -/
theorem convex_powerCell {ι : Type*} (s : ι → V) (w : ι → ℝ) (i : ι) :
    Convex ℝ (powerCell s w i) :=
  powerCell_eq_iInter_powerHalfSpace s w i ▸
    convex_iInter fun j ↦ convex_powerHalfSpace (s i) (w i) (s j) (w j)

/-- Every open power cell in a real inner product space is convex. -/
theorem convex_openPowerCell {ι : Type*} (s : ι → V) (w : ι → ℝ) (i : ι) :
    Convex ℝ (openPowerCell s w i) :=
  openPowerCell_eq_biInter_openPowerHalfSpace s w i ▸
    convex_iInter₂ fun j _ ↦ convex_openPowerHalfSpace (s i) (w i) (s j) (w j)

end InnerProductSpace

/-! ### Cell Centroids, Laguerre Distortion Energy, and Lloyd's Update Map -/

section DistortionDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Laguerre distortion energy
$\mathcal{E}_\mu(T, s, w) = \sum_{i \in \iota} \int_{T_i} \pi_{\mathrm{Lag}}(s_i, w_i; x)\,d\mu(x)$
of a finite indexed family of cells $T : \iota \to \mathrm{Set}\,X$. -/
noncomputable def laguerreDistortion (μ : Measure X) {ι : Type*} [Fintype ι]
    (T : ι → Set X) (s : ι → X) (w : ι → ℝ) : ℝ :=
  ∑ i : ι, ∫ x in T i, laguerrePower (s i) (w i) x ∂μ

/-- Definitional sum-of-integrals unfolding of `Metric.laguerreDistortion`. -/
lemma laguerreDistortion_def (μ : Measure X) {ι : Type*} [Fintype ι]
    (T : ι → Set X) (s : ι → X) (w : ι → ℝ) :
    laguerreDistortion μ T s w = ∑ i : ι, ∫ x in T i, laguerrePower (s i) (w i) x ∂μ := by rfl

/-- The marginal Laguerre energy
$E_\mu(s, w) = \mathcal{E}_\mu(T^{\mathrm{Lag}}(s, w), s, w)$ evaluated on the lexicographic
Laguerre partition `Metric.lexLaguerreCell s w`. -/
noncomputable def marginalLaguerreEnergy (μ : Measure X) {k : ℕ} (s : Fin k → X)
    (w : Fin k → ℝ) : ℝ := laguerreDistortion μ (lexLaguerreCell s w) s w

/-- Definitional unfolding of `Metric.marginalLaguerreEnergy`. -/
lemma marginalLaguerreEnergy_def (μ : Measure X) {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) :
    marginalLaguerreEnergy μ s w = laguerreDistortion μ (lexLaguerreCell s w) s w := by rfl

end DistortionDefs

section CentroidAndLloydDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]

/-- The Borel cell centroid $\mathrm{cent}_\mu(A, s_0)$ of a set $A \subseteq V$ with fallback
point $s_0 \in V$ under a measure $\mu$: equal to $s_0$ when $\mu(A) = 0$ and to
$\mu(A)^{-1} \int_A x\,d\mu(x)$ otherwise. -/
noncomputable def cellCentroid (μ : Measure V) (A : Set V) (s₀ : V) : V :=
  if μ A = 0 then s₀ else (μ.real A)⁻¹ • ∫ x in A, x ∂μ

/-- Definitional piecewise unfolding of `Metric.cellCentroid`. -/
lemma cellCentroid_def (μ : Measure V) (A : Set V) (s₀ : V) :
    cellCentroid μ A s₀ = if μ A = 0 then s₀ else (μ.real A)⁻¹ • ∫ x in A, x ∂μ := by rfl

/-- On a $\mu$-null set `A`, `Metric.cellCentroid` returns the fallback point `s₀`. -/
@[simp, grind =]
lemma cellCentroid_of_measure_eq_zero {μ : Measure V} {A : Set V} (hA : μ A = 0) (s₀ : V) :
    cellCentroid μ A s₀ = s₀ := by simp [cellCentroid_def, hA]

/-- On a set `A` of nonzero $\mu$-measure, `Metric.cellCentroid` equals the normalized Bochner
integral `(μ.real A)⁻¹ • ∫ x in A, x ∂μ`. -/
lemma cellCentroid_of_measure_ne_zero {μ : Measure V} {A : Set V} (hA : μ A ≠ 0) (s₀ : V) :
    cellCentroid μ A s₀ = (μ.real A)⁻¹ • ∫ x in A, x ∂μ := by simp [cellCentroid_def, hA]

/-- One step of Lloyd's alternating minimization map
$\Lambda_{\mu, w}(s)_i = \mathrm{cent}_\mu(T^{\mathrm{Lag}}_i(s, w), s_i)$, moving each site $s_i$
to the centroid of its lexicographic Laguerre cell (retaining $s_i$ if that cell is $\mu$-null). -/
noncomputable def lloydStep (μ : Measure V) {k : ℕ} (w : Fin k → ℝ) (s : Fin k → V)
    (i : Fin k) : V := cellCentroid μ (lexLaguerreCell s w i) (s i)

/-- Definitional unfolding of `Metric.lloydStep`. -/
lemma lloydStep_def (μ : Measure V) {k : ℕ} (w : Fin k → ℝ) (s : Fin k → V) :
    lloydStep μ w s = fun i ↦ cellCentroid μ (lexLaguerreCell s w i) (s i) := by rfl

/-- Coordinate evaluation of `Metric.lloydStep μ w s` at index `i`. -/
@[simp, grind =]
lemma lloydStep_apply (μ : Measure V) {k : ℕ} (w : Fin k → ℝ) (s : Fin k → V) (i : Fin k) :
    lloydStep μ w s i = cellCentroid μ (lexLaguerreCell s w i) (s i) := by rfl

/-- Predicate asserting that a site configuration $s : \mathrm{Fin}\,k \to V$ is a fixed point of
Lloyd's update map (`lloydStep μ w s = s`), i.e., a centroidal Laguerre configuration. -/
def IsCentroidalLaguerreConfig (μ : Measure V) {k : ℕ} (w : Fin k → ℝ) (s : Fin k → V) : Prop :=
  lloydStep μ w s = s

/-- Definitional unfolding of `Metric.IsCentroidalLaguerreConfig`. -/
lemma isCentroidalLaguerreConfig_def (μ : Measure V) {k : ℕ} (w : Fin k → ℝ) (s : Fin k → V) :
    IsCentroidalLaguerreConfig μ w s = (lloydStep μ w s = s) := by rfl

/-- Equivalence unfolding of `Metric.IsCentroidalLaguerreConfig`. -/
@[simp, grind =]
lemma isCentroidalLaguerreConfig_iff {μ : Measure V} {k : ℕ} {w : Fin k → ℝ} {s : Fin k → V} :
    IsCentroidalLaguerreConfig μ w s ↔ lloydStep μ w s = s := Iff.rfl

end CentroidAndLloydDefs

/-! ### Measurability and Second-Moment Integrability Transfer -/

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every closed power cell in a pseudometric space with measurable open sets is measurable. -/
theorem measurableSet_powerCell {ι : Type*} (s : ι → X) (w : ι → ℝ) (i : ι) :
    MeasurableSet (powerCell s w i) := (isClosed_powerCell s w i).measurableSet

/-- Every lexicographic Laguerre cell is measurable when open sets are measurable. -/
theorem measurableSet_lexLaguerreCell {k : ℕ} (s : Fin k → X) (w : Fin k → ℝ) (i : Fin k) :
    MeasurableSet (lexLaguerreCell s w i) := by
  rw [lexLaguerreCell_def]
  exact (isClosed_powerCell s w i).measurableSet.diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      (isClosed_powerCell s w j).measurableSet)

end Measurability

section MomentIntegrability

private lemma integrable_finset_inf'_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {t : Finset ι} (ht : t.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun x ↦ t.inf' ht fun i ↦ f i x) μ := by
  simpa only [← Finset.inf'_apply] using
    Finset.inf'_induction (p := fun h ↦ Integrable h μ) ht f (fun _ h₁ _ h₂ ↦ h₁.inf h₂) hf

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {μ : Measure V} [IsFiniteMeasure μ]

/-- Under a finite measure $\mu$ on a separable Borel normed group $V$, finite second moment
$\int \|x\|^2\,d\mu < \infty$ implies Bochner integrability of the identity map $x \mapsto x$. -/
theorem integrable_id_of_integrable_norm_sq [SecondCountableTopology V]
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) : Integrable (fun x : V ↦ x) μ := by
  refine Integrable.mono' (hμ.add (integrable_const (1 : ℝ)))
    continuous_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Under a finite measure $\mu$ on a normed group $V$ with measurable open sets, finite second
moment $\int \|x\|^2\,d\mu < \infty$ implies integrability of $x \mapsto \|x - z\|^2$. -/
theorem integrable_norm_sub_sq_of_integrable_norm_sq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) (z : V) :
    Integrable (fun x : V ↦ ‖x - z‖ ^ 2) μ := by
  refine Integrable.mono' ((hμ.const_mul 2).add (integrable_const (2 * ‖z‖ ^ 2)))
    (((continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_sub_le x z, norm_nonneg (x - z), sq_nonneg (‖x‖ - ‖z‖)]

/-- Under a finite measure $\mu$ with finite second moment, `laguerrePower z w₀` is integrable. -/
theorem integrable_laguerrePower_of_integrable_norm_sq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) (z : V) (w₀ : ℝ) :
    Integrable (laguerrePower z w₀) μ := by
  have heq : laguerrePower z w₀ = fun x : V ↦ ‖x - z‖ ^ 2 - w₀ :=
    funext (laguerrePower_eq_norm_sub_sq z w₀)
  exact heq ▸ (integrable_norm_sub_sq_of_integrable_norm_sq hμ z).sub (integrable_const w₀)

/-- Under a finite measure $\mu$ with finite second moment, the pointwise minimum of finitely many
Laguerre power functions over a nonempty finite index type $\iota$ is integrable. -/
theorem integrable_inf_laguerrePower_of_integrable_norm_sq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → V) (w : ι → ℝ) :
    Integrable (fun x ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j : ι ↦ laguerrePower (s j) (w j) x)) μ :=
  integrable_finset_inf'_of_integrable Finset.univ_nonempty fun j _ ↦
    integrable_laguerrePower_of_integrable_norm_sq hμ (s j) (w j)

end MomentIntegrability

/-! ### Huygens--Steiner Identity, Partition Optimality, and Quantitative Lloyd Descent -/

section HuygensSteiner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
  {μ : Measure V} [IsFiniteMeasure μ]

/-- **Huygens--Steiner second-moment identity**: for any set $A \subseteq V$ with $\mu(A) \ne 0$,
any fallback $s_0 \in V$, and any $z \in V$, setting $c = \mathrm{cent}_\mu(A, s_0)$ gives
$\int_A \|x - z\|^2\,d\mu(x) = \int_A \|x - c\|^2\,d\mu(x) + \mu(A)\,\|z - c\|^2$. -/
theorem setIntegral_norm_sub_sq_eq_cellCentroid
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {A : Set V} (s₀ z : V) (hA : μ A ≠ 0) :
    ∫ x in A, ‖x - z‖ ^ 2 ∂μ =
      (∫ x in A, ‖x - cellCentroid μ A s₀‖ ^ 2 ∂μ) +
        μ.real A * ‖z - cellCentroid μ A s₀‖ ^ 2 := by
  set c := cellCentroid μ A s₀
  have hc : c = (μ.real A)⁻¹ • ∫ x in A, x ∂μ := cellCentroid_of_measure_ne_zero hA s₀
  have hreal_ne : μ.real A ≠ 0 := (ENNReal.toReal_pos hA (measure_ne_top μ A)).ne'
  have hid : IntegrableOn (fun x : V ↦ x) A μ :=
    (integrable_id_of_integrable_norm_sq hμ).integrableOn
  have hsub : IntegrableOn (fun x : V ↦ x - c) A μ := hid.sub integrableOn_const
  have hint_sub : ∫ x in A, (x - c) ∂μ = 0 := by
    rw [integral_sub hid integrableOn_const, setIntegral_const, hc, smul_inv_smul₀ hreal_ne,
      sub_self]
  have hcross_int : IntegrableOn (fun x : V ↦ 2 * ⟪c - z, x - c⟫) A μ :=
    ((innerSL ℝ (c - z)).integrable_comp hsub).const_mul 2
  have hcross_zero : ∫ x in A, 2 * ⟪c - z, x - c⟫ ∂μ = 0 := by
    rw [integral_const_mul]
    have hcomm : ∫ x in A, ⟪c - z, x - c⟫ ∂μ = ⟪c - z, ∫ x in A, (x - c) ∂μ⟫ :=
      (innerSL ℝ (c - z)).integral_comp_comm hsub
    rw [hcomm, hint_sub, inner_zero_right, mul_zero]
  have h1 : IntegrableOn (fun x : V ↦ ‖x - c‖ ^ 2) A μ :=
    (integrable_norm_sub_sq_of_integrable_norm_sq hμ c).integrableOn
  have h3 : IntegrableOn (fun _ : V ↦ ‖z - c‖ ^ 2) A μ := integrableOn_const
  have h12 : IntegrableOn (fun x : V ↦ ‖x - c‖ ^ 2 + 2 * ⟪c - z, x - c⟫) A μ :=
    h1.add hcross_int
  have hexpand : (fun x : V ↦ ‖x - z‖ ^ 2) =
      fun x : V ↦ (‖x - c‖ ^ 2 + 2 * ⟪c - z, x - c⟫) + ‖z - c‖ ^ 2 := by
    ext x
    have hxz : x - z = (x - c) + (c - z) := by abel
    rw [hxz, norm_add_sq_real, real_inner_comm (x - c) (c - z), norm_sub_rev c z]
  rw [hexpand, integral_add h12 h3, integral_add h1 hcross_int, hcross_zero, add_zero,
    setIntegral_const, smul_eq_mul]

/-- Positive-measure formulation of the Huygens--Steiner identity (`0 < μ A`). -/
theorem setIntegral_norm_sub_sq_eq_cellCentroid_of_pos
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {A : Set V} (s₀ z : V) (hA : 0 < μ A) :
    ∫ x in A, ‖x - z‖ ^ 2 ∂μ =
      (∫ x in A, ‖x - cellCentroid μ A s₀‖ ^ 2 ∂μ) +
        μ.real A * ‖z - cellCentroid μ A s₀‖ ^ 2 :=
  setIntegral_norm_sub_sq_eq_cellCentroid hμ s₀ z hA.ne'

/-- At the fallback point $z = s_0$, the Huygens--Steiner identity holds unconditionally for every
set $A \subseteq V$ (whether $\mu(A) > 0$ or $\mu(A) = 0$). -/
theorem setIntegral_norm_sub_sq_fallback_eq_cellCentroid
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) (A : Set V) (s₀ : V) :
    ∫ x in A, ‖x - s₀‖ ^ 2 ∂μ =
      (∫ x in A, ‖x - cellCentroid μ A s₀‖ ^ 2 ∂μ) +
        μ.real A * ‖s₀ - cellCentroid μ A s₀‖ ^ 2 := by
  by_cases hA : μ A = 0; · simp [Measure.real, hA]
  exact setIntegral_norm_sub_sq_eq_cellCentroid hμ s₀ s₀ hA

/-- Laguerre-power Huygens--Steiner identity when $\mu(A) \ne 0$. -/
theorem setIntegral_laguerrePower_eq_cellCentroid
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {A : Set V} (s₀ z : V) (w₀ : ℝ) (hA : μ A ≠ 0) :
    ∫ x in A, laguerrePower z w₀ x ∂μ =
      (∫ x in A, laguerrePower (cellCentroid μ A s₀) w₀ x ∂μ) +
        μ.real A * ‖z - cellCentroid μ A s₀‖ ^ 2 := by
  set c := cellCentroid μ A s₀
  have hz : laguerrePower z w₀ = fun x : V ↦ ‖x - z‖ ^ 2 - w₀ :=
    funext (laguerrePower_eq_norm_sub_sq z w₀)
  have hc : laguerrePower c w₀ = fun x : V ↦ ‖x - c‖ ^ 2 - w₀ :=
    funext (laguerrePower_eq_norm_sub_sq c w₀)
  rw [hz, hc,
    integral_sub (integrable_norm_sub_sq_of_integrable_norm_sq hμ z).integrableOn
      integrableOn_const,
    integral_sub (integrable_norm_sub_sq_of_integrable_norm_sq hμ c).integrableOn
      integrableOn_const,
    setIntegral_norm_sub_sq_eq_cellCentroid hμ s₀ z hA]
  ring

/-- Unconditional Laguerre-power Huygens--Steiner identity at the fallback site $z = s_0$. -/
theorem setIntegral_laguerrePower_fallback_eq_cellCentroid
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) (A : Set V) (s₀ : V) (w₀ : ℝ) :
    ∫ x in A, laguerrePower s₀ w₀ x ∂μ =
      (∫ x in A, laguerrePower (cellCentroid μ A s₀) w₀ x ∂μ) +
        μ.real A * ‖s₀ - cellCentroid μ A s₀‖ ^ 2 := by
  by_cases hA : μ A = 0; · simp [Measure.real, hA]
  exact setIntegral_laguerrePower_eq_cellCentroid hμ s₀ s₀ w₀ hA

end HuygensSteiner

section PartitionOptimality

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {μ : Measure V} [IsFiniteMeasure μ]

/-- For $k \ge 1$, the marginal Laguerre energy equals the integral over $V$ of the pointwise
minimum of the Laguerre powers across `Fin k`. -/
theorem marginalLaguerreEnergy_eq_integral_inf
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    (s : Fin k → V) (w : Fin k → ℝ) :
    marginalLaguerreEnergy μ s w =
      ∫ x, (Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin k ↦ laguerrePower (s j) (w j) x)) ∂μ := by
  let g : V → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ laguerrePower (s j) (w j) x)
  have hg : Integrable g μ := integrable_inf_laguerrePower_of_integrable_norm_sq hμ s w
  have hmeas : ∀ i : Fin k, MeasurableSet (lexLaguerreCell s w i) :=
    measurableSet_lexLaguerreCell s w
  calc
    marginalLaguerreEnergy μ s w
      = ∑ i : Fin k, ∫ x in lexLaguerreCell s w i, laguerrePower (s i) (w i) x ∂μ := rfl
    _ = ∑ i : Fin k, ∫ x in lexLaguerreCell s w i, g x ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hmeas i) fun x hx ↦ ?_
      exact laguerrePower_eq_inf_of_mem_lexLaguerreCell hx
    _ = ∫ x in ⋃ i : Fin k, lexLaguerreCell s w i, g x ∂μ :=
      (integral_iUnion_fintype hmeas (pairwise_disjoint_lexLaguerreCell s w)
        fun _ ↦ hg.integrableOn).symm
    _ = ∫ x, g x ∂μ := by rw [iUnion_lexLaguerreCell s w, setIntegral_univ]

/-- **Partition optimality of the lexicographic Laguerre tessellation**: for any pairwise disjoint
measurable partition $T : \mathrm{Fin}\,k \to \mathrm{Set}\,V$ covering $V$, the marginal Laguerre
energy is at most the Laguerre distortion of $T$. -/
theorem marginalLaguerreEnergy_le_laguerreDistortion
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    (s : Fin k → V) (w : Fin k → ℝ) {T : Fin k → Set V}
    (hT_meas : ∀ i : Fin k, MeasurableSet (T i))
    (hT_disj : Pairwise (Disjoint on T))
    (hT_cov : ⋃ i : Fin k, T i = Set.univ) :
    marginalLaguerreEnergy μ s w ≤ laguerreDistortion μ T s w := by
  let g : V → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ laguerrePower (s j) (w j) x)
  have hg : Integrable g μ := integrable_inf_laguerrePower_of_integrable_norm_sq hμ s w
  calc
    marginalLaguerreEnergy μ s w = ∫ x, g x ∂μ :=
      marginalLaguerreEnergy_eq_integral_inf hμ s w
    _ = ∫ x in ⋃ i : Fin k, T i, g x ∂μ := by rw [hT_cov, setIntegral_univ]
    _ = ∑ i : Fin k, ∫ x in T i, g x ∂μ :=
      integral_iUnion_fintype hT_meas hT_disj fun _ ↦ hg.integrableOn
    _ ≤ ∑ i : Fin k, ∫ x in T i, laguerrePower (s i) (w i) x ∂μ := by
      refine Finset.sum_le_sum fun i _ ↦ integral_mono hg.integrableOn
        (integrable_laguerrePower_of_integrable_norm_sq hμ (s i) (w i)).integrableOn fun x ↦ ?_
      exact Finset.inf'_le (fun j : Fin k ↦ laguerrePower (s j) (w j) x) (Finset.mem_univ i)
    _ = laguerreDistortion μ T s w := rfl

end PartitionOptimality

section LloydDescent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
  {μ : Measure V} [IsFiniteMeasure μ]

/-- Exact centroid-step distortion identity holding the partition `lexLaguerreCell s w` fixed:
moving sites from $s$ to `lloydStep μ w s` reduces `laguerreDistortion` on `lexLaguerreCell s w` by
$\sum_i \mu(T^{\mathrm{Lag}}_i(s, w)) \|\Lambda_{\mu, w}(s)_i - s_i\|^2$. -/
theorem laguerreDistortion_lloydStep_add_sq_eq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} (s : Fin k → V) (w : Fin k → ℝ) :
    laguerreDistortion μ (lexLaguerreCell s w) (lloydStep μ w s) w +
        ∑ i : Fin k, μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2 =
      marginalLaguerreEnergy μ s w := by
  rw [marginalLaguerreEnergy_def, laguerreDistortion_def, laguerreDistortion_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lloydStep_apply, norm_sub_rev]
  exact (setIntegral_laguerrePower_fallback_eq_cellCentroid hμ
    (lexLaguerreCell s w i) (s i) (w i)).symm

/-- **Quantitative quadratic descent of Lloyd's alternating minimization**: one step of
`Metric.lloydStep` decreases `Metric.marginalLaguerreEnergy` by at least
$\sum_i \mu(T^{\mathrm{Lag}}_i(s, w)) \|\Lambda_{\mu, w}(s)_i - s_i\|^2$. -/
theorem marginalLaguerreEnergy_lloydStep_add_sq_le
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    (s : Fin k → V) (w : Fin k → ℝ) :
    marginalLaguerreEnergy μ (lloydStep μ w s) w +
        ∑ i : Fin k, μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2 ≤
      marginalLaguerreEnergy μ s w := by
  calc
    marginalLaguerreEnergy μ (lloydStep μ w s) w +
        ∑ i : Fin k, μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2
      ≤ laguerreDistortion μ (lexLaguerreCell s w) (lloydStep μ w s) w +
          ∑ i : Fin k, μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2 := by
        gcongr
        exact marginalLaguerreEnergy_le_laguerreDistortion hμ (lloydStep μ w s) w
          (measurableSet_lexLaguerreCell s w) (pairwise_disjoint_lexLaguerreCell s w)
          (iUnion_lexLaguerreCell s w)
    _ = marginalLaguerreEnergy μ s w := laguerreDistortion_lloydStep_add_sq_eq hμ s w

/-- One step of Lloyd's alternating minimization does not increase the marginal Laguerre energy. -/
theorem marginalLaguerreEnergy_lloydStep_le
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    (s : Fin k → V) (w : Fin k → ℝ) :
    marginalLaguerreEnergy μ (lloydStep μ w s) w ≤ marginalLaguerreEnergy μ s w := by
  have hdesc := marginalLaguerreEnergy_lloydStep_add_sq_le hμ s w
  have hnonneg :
      0 ≤ ∑ i : Fin k, μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  linarith

/-- Along iterates $n \mapsto \Lambda_{\mu, w}^{[n]}(s)$, the marginal Laguerre energy is
non-increasing (`Antitone`). -/
theorem antitone_marginalLaguerreEnergy_iterate_lloydStep
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    (s : Fin k → V) (w : Fin k → ℝ) :
    Antitone (fun n : ℕ ↦ marginalLaguerreEnergy μ ((lloydStep μ w)^[n] s) w) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact marginalLaguerreEnergy_lloydStep_le hμ ((lloydStep μ w)^[n] s) w

/-- **Active-cell stationarity of Lloyd's update**: if `marginalLaguerreEnergy` does not decrease
under one step of `lloydStep`, then every active cell ($\mu(T^{\mathrm{Lag}}_i(s, w)) \ne 0$) is
centroidal (`lloydStep μ w s i = s i`). -/
theorem lloydStep_eq_of_marginalLaguerreEnergy_eq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    {s : Fin k → V} {w : Fin k → ℝ}
    (heq : marginalLaguerreEnergy μ (lloydStep μ w s) w = marginalLaguerreEnergy μ s w)
    {i : Fin k} (hi : μ (lexLaguerreCell s w i) ≠ 0) :
    lloydStep μ w s i = s i := by
  have hdesc := marginalLaguerreEnergy_lloydStep_add_sq_le hμ s w
  have hsum_le :
      ∑ j : Fin k, μ.real (lexLaguerreCell s w j) * ‖lloydStep μ w s j - s j‖ ^ 2 ≤ 0 := by linarith
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ μ.real (lexLaguerreCell s w j) * ‖lloydStep μ w s j - s j‖ ^ 2 :=
    fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum_eq :
      ∑ j : Fin k, μ.real (lexLaguerreCell s w j) * ‖lloydStep μ w s j - s j‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nonneg)
  have hi_zero :
      μ.real (lexLaguerreCell s w i) * ‖lloydStep μ w s i - s i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq i (Finset.mem_univ i)
  have hreal_pos : 0 < μ.real (lexLaguerreCell s w i) :=
    ENNReal.toReal_pos hi (measure_ne_top μ _)
  have hnorm_sq : ‖lloydStep μ w s i - s i‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hi_zero).resolve_left hreal_pos.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Since inactive cells fix $s_i$ by definition of `Metric.cellCentroid`, stationarity of
`marginalLaguerreEnergy` characterizes centroidal Laguerre configurations
(`lloydStep μ w s = s`). -/
theorem isCentroidalLaguerreConfig_iff_marginalLaguerreEnergy_eq
    (hμ : Integrable (fun x : V ↦ ‖x‖ ^ 2) μ) {k : ℕ} [NeZero k]
    {s : Fin k → V} {w : Fin k → ℝ} :
    IsCentroidalLaguerreConfig μ w s ↔
      marginalLaguerreEnergy μ (lloydStep μ w s) w = marginalLaguerreEnergy μ s w := by
  refine ⟨fun h ↦ by rw [isCentroidalLaguerreConfig_iff.mp h], fun heq ↦ ?_⟩
  rw [isCentroidalLaguerreConfig_iff]; ext i
  by_cases hi : μ (lexLaguerreCell s w i) = 0
  · rw [lloydStep_apply, cellCentroid_of_measure_eq_zero hi]
  · exact lloydStep_eq_of_marginalLaguerreEnergy_eq hμ heq hi

end LloydDescent

/-! ### Explicit Strict-Descent and Centroidality Witnesses on $\mathbb{R}$ -/

section RealStrictDescentWitness

/-- The symmetric two-point probability measure
$\mu = \frac{1}{2}(\delta_0 + \delta_2)$ on $\mathbb{R}$. -/
noncomputable def twoPointSymmetricDirac : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac 2)

/-- Definitional unfolding of `Metric.twoPointSymmetricDirac`. -/
lemma twoPointSymmetricDirac_def :
    twoPointSymmetricDirac = (1 / 2 : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac 2) := by rfl

/-- `Metric.twoPointSymmetricDirac` is a finite Borel measure on $\mathbb{R}$. -/
scoped instance instIsFiniteMeasureTwoPointSymmetricDirac :
    IsFiniteMeasure twoPointSymmetricDirac := ⟨by simp [twoPointSymmetricDirac_def]⟩

/-- The second moment $x \mapsto \|x\|^2$ is integrable under `Metric.twoPointSymmetricDirac`. -/
theorem integrable_norm_sq_twoPointSymmetricDirac :
    Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) twoPointSymmetricDirac := by
  rw [twoPointSymmetricDirac_def]
  exact ((integrable_dirac (a := (0 : ℝ)) (by simp)).add_measure
    (integrable_dirac (a := (2 : ℝ)) (by norm_num))).smul_measure (by norm_num)

private lemma setIntegral_twoPointSymmetricDirac {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (A : Set ℝ)
    [Decidable ((0 : ℝ) ∈ A)] [Decidable ((2 : ℝ) ∈ A)] :
    ∫ x in A, f x ∂twoPointSymmetricDirac =
      (1 / 2 : ℝ) • ((if (0 : ℝ) ∈ A then f 0 else 0) + (if (2 : ℝ) ∈ A then f 2 else 0)) := by
  rw [twoPointSymmetricDirac_def, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_add, integral_add_measure (integrable_dirac (by finiteness)).integrableOn
      (integrable_dirac (by finiteness)).integrableOn, setIntegral_dirac f 0 A,
    setIntegral_dirac f 2 A]
  congr 1; norm_num

private lemma powerCell_two_zero_of_lt {a b : ℝ} (hab : a < b) :
    powerCell ![a, b] 0 0 = Set.Iic ((a + b) / 2) := by
  ext x
  simp only [mem_powerCell_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, laguerrePower_zero, Real.dist_eq, Set.mem_Iic]
  exact ⟨fun ⟨_, h⟩ ↦ by nlinarith [sq_abs (x - a), sq_abs (x - b)],
    fun hx ↦ ⟨le_rfl, by nlinarith [sq_abs (x - a), sq_abs (x - b)]⟩⟩

private lemma powerCell_two_one_of_lt {a b : ℝ} (hab : a < b) :
    powerCell ![a, b] 0 1 = Set.Ici ((a + b) / 2) := by
  ext x
  simp only [mem_powerCell_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, laguerrePower_zero, Real.dist_eq, Set.mem_Ici]
  exact ⟨fun ⟨h, _⟩ ↦ by nlinarith [sq_abs (x - a), sq_abs (x - b)],
    fun hx ↦ ⟨by nlinarith [sq_abs (x - a), sq_abs (x - b)], le_rfl⟩⟩

private lemma lexLaguerreCell_two_zero_of_lt {a b : ℝ} (hab : a < b) :
    lexLaguerreCell ![a, b] 0 0 = Set.Iic ((a + b) / 2) := by
  ext; simp [lexLaguerreCell_def, powerCell_two_zero_of_lt hab]

private lemma lexLaguerreCell_two_one_of_lt {a b : ℝ} (hab : a < b) :
    lexLaguerreCell ![a, b] 0 1 = Set.Ioi ((a + b) / 2) := by
  ext x
  have hlt : ∀ j : Fin 2, j < 1 ↔ j = 0 := by decide
  simp only [lexLaguerreCell_def, Set.mem_sdiff, powerCell_two_one_of_lt hab, Set.mem_Ici,
    Set.mem_iUnion, hlt, exists_prop, exists_eq_left, powerCell_two_zero_of_lt hab, Set.mem_Iic,
    not_le, Set.mem_Ioi]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

private lemma cellCentroid_twoPointSymmetricDirac_half {A : Set ℝ} (hA : MeasurableSet A)
    (s₀ : ℝ) [Decidable ((2 : ℝ) ∈ A)]
    (hmem : ((0 : ℝ) ∈ A ∧ (2 : ℝ) ∉ A) ∨ ((0 : ℝ) ∉ A ∧ (2 : ℝ) ∈ A)) :
    cellCentroid twoPointSymmetricDirac A s₀ = if (2 : ℝ) ∈ A then 2 else 0 := by
  let _ : Decidable ((0 : ℝ) ∈ A) := Classical.propDecidable _
  have hm : twoPointSymmetricDirac A = 1 / 2 := by
    rcases hmem with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
      simp [twoPointSymmetricDirac_def, Measure.dirac_apply' _ hA, Set.indicator, h0, h2]
  have hne : twoPointSymmetricDirac A ≠ 0 := by rw [hm]; norm_num
  rw [cellCentroid_of_measure_ne_zero hne, setIntegral_twoPointSymmetricDirac]
  rcases hmem with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> simp [Measure.real, hm, h0, h2]

private lemma lloydStep_twoPointSymmetricDirac_of_sum_eq_two {a b : ℝ} (hab : a < b)
    (hsum : (a + b) / 2 = 1) :
    lloydStep twoPointSymmetricDirac 0 ![a, b] = ![0, 2] := by
  classical
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, lloydStep_apply, Matrix.cons_val_zero,
      lexLaguerreCell_two_zero_of_lt hab, hsum]
    rw [cellCentroid_twoPointSymmetricDirac_half measurableSet_Iic a
      (Or.inl ⟨by norm_num, by norm_num⟩)]
    norm_num
  · simp only [Fin.mk_one, lloydStep_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      lexLaguerreCell_two_one_of_lt hab, hsum]
    rw [cellCentroid_twoPointSymmetricDirac_half measurableSet_Ioi b
      (Or.inr ⟨by norm_num, by norm_num⟩)]
    norm_num

private lemma marginalLaguerreEnergy_twoPointSymmetricDirac_of_sum_eq_two {a b : ℝ} (hab : a < b)
    (hsum : (a + b) / 2 = 1) :
    marginalLaguerreEnergy twoPointSymmetricDirac ![a, b] 0 =
      ((0 - a) ^ 2 + (2 - b) ^ 2) / 2 := by
  classical
  rw [marginalLaguerreEnergy_def, laguerreDistortion_def, Fin.sum_univ_two,
    lexLaguerreCell_two_zero_of_lt hab, lexLaguerreCell_two_one_of_lt hab, hsum,
    setIntegral_twoPointSymmetricDirac, setIntegral_twoPointSymmetricDirac]
  simp only [Set.mem_Iic, Set.mem_Ioi, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, laguerrePower_zero, Real.dist_eq, sq_abs]
  norm_num; ring

/-- Starting from $s = (-1, 3)$ on $\mathbb{R}$ with $\mu = \frac{1}{2}(\delta_0 + \delta_2)$ and
zero weights, one Lloyd step moves the sites to $(0, 2)$. -/
theorem lloydStep_twoPointSymmetricDirac_neg_one_three :
    lloydStep twoPointSymmetricDirac 0 ![-1, (3 : ℝ)] = ![0, 2] :=
  lloydStep_twoPointSymmetricDirac_of_sum_eq_two (by norm_num) (by norm_num)

/-- At $s = (-1, 3)$ and $w = (0, 0)$ under $\mu = \frac{1}{2}(\delta_0 + \delta_2)$, the marginal
Laguerre energy equals $1$. -/
theorem marginalLaguerreEnergy_twoPointSymmetricDirac_neg_one_three :
    marginalLaguerreEnergy twoPointSymmetricDirac ![-1, (3 : ℝ)] 0 = 1 := by
  norm_num [marginalLaguerreEnergy_twoPointSymmetricDirac_of_sum_eq_two (a := -1) (b := 3)
    (by norm_num) (by norm_num)]

/-- At $s = (0, 2)$ and $w = (0, 0)$ under $\mu = \frac{1}{2}(\delta_0 + \delta_2)$, the marginal
Laguerre energy equals $0$. -/
theorem marginalLaguerreEnergy_twoPointSymmetricDirac_zero_two :
    marginalLaguerreEnergy twoPointSymmetricDirac ![(0 : ℝ), 2] 0 = 0 := by
  norm_num [marginalLaguerreEnergy_twoPointSymmetricDirac_of_sum_eq_two (a := 0) (b := 2)
    (by norm_num) (by norm_num)]

/-- After one Lloyd step from $s = (-1, 3)$ under $\mu = \frac{1}{2}(\delta_0 + \delta_2)$, the
marginal Laguerre energy drops to $0$. -/
theorem marginalLaguerreEnergy_lloydStep_twoPointSymmetricDirac_neg_one_three :
    marginalLaguerreEnergy twoPointSymmetricDirac
      (lloydStep twoPointSymmetricDirac 0 ![-1, (3 : ℝ)]) 0 = 0 := by
  rw [lloydStep_twoPointSymmetricDirac_neg_one_three,
    marginalLaguerreEnergy_twoPointSymmetricDirac_zero_two]

/-- Explicit strict Lloyd energy descent $0 < 1$ on $\mathbb{R}$ from $s = (-1, 3)$ to
$\Lambda_{\mu, 0}(s) = (0, 2)$ under $\mu = \frac{1}{2}(\delta_0 + \delta_2)$. -/
theorem marginalLaguerreEnergy_lloydStep_twoPointSymmetricDirac_lt :
    marginalLaguerreEnergy twoPointSymmetricDirac
      (lloydStep twoPointSymmetricDirac 0 ![-1, (3 : ℝ)]) 0 <
    marginalLaguerreEnergy twoPointSymmetricDirac ![-1, (3 : ℝ)] 0 := by
  rw [marginalLaguerreEnergy_lloydStep_twoPointSymmetricDirac_neg_one_three,
    marginalLaguerreEnergy_twoPointSymmetricDirac_neg_one_three]
  exact zero_lt_one

/-- The configuration $(0, 2)$ on $\mathbb{R}$ is a centroidal fixed point of Lloyd's update under
$\mu = \frac{1}{2}(\delta_0 + \delta_2)$ and zero weights. -/
theorem isCentroidalLaguerreConfig_twoPointSymmetricDirac_zero_two :
    IsCentroidalLaguerreConfig twoPointSymmetricDirac 0 ![(0 : ℝ), 2] :=
  isCentroidalLaguerreConfig_iff.mpr
    (lloydStep_twoPointSymmetricDirac_of_sum_eq_two (by norm_num) (by norm_num))

/-- The configuration $(-1, 3)$ on $\mathbb{R}$ is not centroidal under
$\mu = \frac{1}{2}(\delta_0 + \delta_2)$ and zero weights. -/
theorem not_isCentroidalLaguerreConfig_twoPointSymmetricDirac_neg_one_three :
    ¬ IsCentroidalLaguerreConfig twoPointSymmetricDirac 0 ![-1, (3 : ℝ)] := by
  rw [isCentroidalLaguerreConfig_iff, lloydStep_twoPointSymmetricDirac_neg_one_three]
  intro h; have h0 := congr_fun h 0; norm_num at h0

/-- Positive witness for `Metric.IsCentroidalLaguerreConfig` on $\mathbb{R}$ with two distinct
sites. -/
theorem exists_isCentroidalLaguerreConfig_real :
    ∃ s : Fin 2 → ℝ, Function.Injective s ∧
      IsCentroidalLaguerreConfig twoPointSymmetricDirac 0 s :=
  ⟨![0, 2], Matrix.injective_pair_iff_ne.mpr (by norm_num),
    isCentroidalLaguerreConfig_twoPointSymmetricDirac_zero_two⟩

/-- Negative witness for `Metric.IsCentroidalLaguerreConfig` on $\mathbb{R}$ with two distinct
sites. -/
theorem exists_not_isCentroidalLaguerreConfig_real :
    ∃ s : Fin 2 → ℝ, Function.Injective s ∧
      ¬ IsCentroidalLaguerreConfig twoPointSymmetricDirac 0 s :=
  ⟨![-1, 3], Matrix.injective_pair_iff_ne.mpr (by norm_num),
    not_isCentroidalLaguerreConfig_twoPointSymmetricDirac_neg_one_three⟩

end RealStrictDescentWitness

end Metric

end
