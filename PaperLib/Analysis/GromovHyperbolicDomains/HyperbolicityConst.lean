module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree

/-!
# Sharp Gromov Four-Point and Rips Slim-Triangle Hyperbolicity Constants

Defines the pointwise four-point defect `Metric.fourPointDefect`, sharp Gromov four-point constant
`Metric.fourPointConst : ℝ≥0∞`, and sharp Rips slim-triangle constant `Metric.ripsConst : ℝ≥0∞` on
arbitrary pseudometric spaces, with exact equivalences to `Metric.IsDeltaHyperbolic`,
`Metric.IsGromovHyperbolicWith`, and `Metric.IsRipsHyperbolic` (including infimum attainment
without properness), $0$-hyperbolicity deficit decomposition, universal half-diameter bounds, bigon
lower bound, isometry/exhaustion functoriality, factor-$4$ bridges, zero-hyperbolicity of metric
and combinatorial trees, and sharp zero, infinite, and nonzero finite witnesses.

## Main declarations

- `Metric.fourPointSum`, `Metric.fourPointDefect`, `Metric.fourPointDefect_eq_half_sub_mid`,
  `Metric.fourPointDefect_le_iff`, `Metric.fourPointDefect_le_half_ediam`,
  `Metric.IsDeltaHyperbolic.zero_three_sums_deficit`,
  `Metric.exists_deficit_of_fourPointConst_eq_zero`: four-point defect, $S_4$ symmetries,
  half-diameter bounds, and $0$-hyperbolicity deficit decomposition.
- `Metric.fourPointConst`, `Metric.fourPointConst_le_ofReal_iff_isDeltaHyperbolic`,
  `Metric.fourPointConst_eq_iInf_isDeltaHyperbolic`, `Metric.fourPointConst_eq_zero_iff`,
  `Metric.fourPointConst_lt_top_iff_isGromovHyperbolicSpace`,
  `Metric.fourPointConst_le_half_ediam`, `Isometry.fourPointConst_le`,
  `Metric.fourPointConst_eq_iSup_of_monotone_union`: sharp four-point constant API.
- `Metric.ripsConst`, `Metric.isRipsHyperbolic_iff_ripsConst_le`,
  `Metric.ripsConst_eq_iSup_infDist`, `Metric.le_ripsConst_of_bigon`,
  `Metric.ripsConst_le_half_ediam`, `Isometry.ripsConst_le`,
  `Metric.ripsConst_le_four_mul_fourPointConst`, `Metric.fourPointConst_le_four_mul_ripsConst`:
  sharp Rips constant API and factor-$4$ bridges.
- `Metric.IsRealTree.fourPointConst_eq_zero`, `Metric.IsRealTree.ripsConst_eq_zero`,
  `SimpleGraph.IsTree.weightedDist_four_point`,
  `SimpleGraph.IsTree.fourPointConst_weightedMetric_eq_zero`,
  `SimpleGraph.IsTree.fourPointConst_withGraphDist_eq_zero`: metric and combinatorial trees.
- `Metric.fourPointConst_real`, `Metric.ripsConst_real`,
  `Metric.fourPointConst_euclidean_fin_two`, `Metric.ripsConst_euclidean_fin_two`,
  `Metric.fourPointConst_diamond_eq_one`, `Metric.fourPointConst_unitSquare_eq_half`,
  `Metric.ripsConst_unitSquare_eq_half`: witnesses.

## References

* Junior Michel, Anier Soria Lorente, Jean Marie-Vilaire, *Sharp Gromov Hyperbolicity Constants
  for Cartesian Products of Finitely Many Trees*, arXiv:2610.24253 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace Metric

/-! ### Section 1: Four-Point Hyperbolicity Defect -/

section FourPointDefect

variable {X : Type*} [PseudoMetricSpace X]

/-- The three opposite-pair distance sums of $(x, y, z, w)$ indexed by `Fin 3`:
$s_0 = d(x, y) + d(z, w)$, $s_1 = d(x, z) + d(y, w)$, and $s_2 = d(x, w) + d(y, z)$. -/
def fourPointSum (x y z w : X) : Fin 3 → ℝ
  | 0 => dist x y + dist z w
  | 1 => dist x z + dist y w
  | 2 => dist x w + dist y z

@[simp, grind =] lemma fourPointSum_zero (x y z w : X) :
    fourPointSum x y z w 0 = dist x y + dist z w := rfl

@[simp, grind =] lemma fourPointSum_one (x y z w : X) :
    fourPointSum x y z w 1 = dist x z + dist y w := rfl

@[simp, grind =] lemma fourPointSum_two (x y z w : X) :
    fourPointSum x y z w 2 = dist x w + dist y z := rfl

/-- Pointwise four-point defect of $(x, y, z, w)$: half the gap between the largest and
second-largest opposite-pair distance sums. -/
noncomputable def fourPointDefect (x y z w : X) : ℝ :=
  let s₁ := dist x y + dist z w; let s₂ := dist x z + dist y w; let s₃ := dist x w + dist y z
  max (s₁ - max s₂ s₃) (max (s₂ - max s₁ s₃) (s₃ - max s₁ s₂)) / 2

lemma fourPointDefect_def (x y z w : X) :
    fourPointDefect x y z w =
      max (dist x y + dist z w - max (dist x z + dist y w) (dist x w + dist y z))
        (max (dist x z + dist y w - max (dist x y + dist z w) (dist x w + dist y z))
          (dist x w + dist y z - max (dist x y + dist z w) (dist x z + dist y w))) / 2 := rfl

/-- The pointwise four-point defect is always nonnegative. -/
theorem fourPointDefect_nonneg (x y z w : X) : 0 ≤ fourPointDefect x y z w := by
  have h : ∀ a b c : ℝ, 0 ≤ max (a - max b c) (max (b - max a c) (c - max a b)) := fun a b c ↦ by
    rcases le_total a b with _ | _ <;> rcases le_total b c with _ | _ <;>
    rcases le_total a c with _ | _ <;> grind
  exact div_nonneg (h _ _ _) zero_le_two

/-- Exact largest-minus-median characterization of `Metric.fourPointDefect`. -/
theorem fourPointDefect_eq_half_sub_mid (x y z w : X) :
    let s₁ := dist x y + dist z w; let s₂ := dist x z + dist y w; let s₃ := dist x w + dist y z
    fourPointDefect x y z w =
      (max s₁ (max s₂ s₃) - max (min s₁ s₂) (max (min s₁ s₃) (min s₂ s₃))) / 2 := by
  have h : ∀ a b c : ℝ, max (a - max b c) (max (b - max a c) (c - max a b)) =
      max a (max b c) - max (min a b) (max (min a c) (min b c)) := fun a b c ↦ by
    rcases le_total a b with _ | _ <;> rcases le_total b c with _ | _ <;>
    rcases le_total a c with _ | _ <;> grind
  dsimp only; rw [fourPointDefect_def, h]

/-- `fourPointDefect x y z w ≤ δ` iff each opposite-pair sum exceeds the max of the other two by
at most $2\delta$. -/
theorem fourPointDefect_le_iff {x y z w : X} {δ : ℝ} :
    fourPointDefect x y z w ≤ δ ↔
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ ∧
      dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + 2 * δ ∧
      dist x w + dist y z ≤ max (dist x y + dist z w) (dist x z + dist y w) + 2 * δ := by
  rw [fourPointDefect_def, div_le_iff₀ zero_lt_two, max_le_iff, max_le_iff]
  simp only [sub_le_iff_le_add', mul_comm δ 2]

/-- Swapping the first two points leaves `Metric.fourPointDefect` unchanged. -/
theorem fourPointDefect_swap_xy (x y z w : X) :
    fourPointDefect y x z w = fourPointDefect x y z w := by
  rw [fourPointDefect_def, fourPointDefect_def, dist_comm y x]
  simp only [add_comm (dist y z) (dist x w), add_comm (dist y w) (dist x z)]
  rw [max_comm (dist x w + dist y z), max_comm (dist x w + dist y z - _)]

/-- Swapping the last two points leaves `Metric.fourPointDefect` unchanged. -/
theorem fourPointDefect_swap_zw (x y z w : X) :
    fourPointDefect x y w z = fourPointDefect x y z w := by
  rw [fourPointDefect_def, fourPointDefect_def, dist_comm w z, max_comm (dist x w + dist y z),
    max_comm (dist x w + dist y z - _)]

/-- Swapping the middle two points leaves `Metric.fourPointDefect` unchanged. -/
theorem fourPointDefect_swap_yz (x y z w : X) :
    fourPointDefect x z y w = fourPointDefect x y z w := by
  rw [fourPointDefect_def, fourPointDefect_def, dist_comm z y,
    max_comm (dist x z + dist y w) (dist x y + dist z w), max_left_comm]

/-- Swapping the first and third points leaves `Metric.fourPointDefect` unchanged. -/
theorem fourPointDefect_swap_xz (x y z w : X) :
    fourPointDefect z y x w = fourPointDefect x y z w :=
  (fourPointDefect_swap_xy y z x w).trans <|
    (fourPointDefect_swap_yz y x z w).trans (fourPointDefect_swap_xy x y z w)

/-- Swapping the pairs $(x, y)$ and $(z, w)$ leaves `Metric.fourPointDefect` unchanged. -/
theorem fourPointDefect_swap_pairs (x y z w : X) :
    fourPointDefect z w x y = fourPointDefect x y z w := by
  rw [fourPointDefect_def, fourPointDefect_def, dist_comm z x, dist_comm w y, dist_comm z y,
    dist_comm w x]
  simp only [add_comm (dist z w) (dist x y), add_comm (dist y z) (dist x w)]

/-- The four-point defect vanishes whenever the first two points coincide. -/
@[simp, grind =] theorem fourPointDefect_self_left (x z w : X) : fourPointDefect x x z w = 0 := by
  refine le_antisymm ?_ (fourPointDefect_nonneg x x z w)
  rw [fourPointDefect_le_iff]; simp only [dist_self, zero_add, mul_zero, add_zero]
  exact ⟨le_max_of_le_left (by simpa only [dist_comm z x] using dist_triangle z x w),
    (add_comm (dist x z) (dist x w)).le.trans (le_max_right _ _),
    (add_comm (dist x w) (dist x z)).le.trans (le_max_right _ _)⟩

/-- The four-point defect vanishes whenever the last two points coincide. -/
@[simp, grind =] theorem fourPointDefect_self_right (x y z : X) : fourPointDefect x y z z = 0 := by
  rw [fourPointDefect_swap_pairs, fourPointDefect_self_left]

private lemma fourPointDefect_le_half_of_dist_le {D : ℝ} (hD : ∀ a b : X, dist a b ≤ D)
    (x y z w : X) : fourPointDefect x y z w ≤ D / 2 := by
  have hbound : ∀ a b c d : X,
      dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + 2 * (D / 2) :=
    fun a b c d ↦ by
      linarith [dist_triangle a c b, dist_triangle a d b, dist_triangle c a d, dist_triangle c b d,
        dist_comm c b, dist_comm d b, dist_comm c a, hD a b, hD c d,
        le_max_left (dist a c + dist b d) (dist a d + dist b c),
        le_max_right (dist a c + dist b d) (dist a d + dist b c)]
  rw [fourPointDefect_le_iff]
  exact ⟨hbound x y z w, by simpa only [dist_comm z y] using hbound x z y w,
    by simpa only [dist_comm w y, dist_comm z w, add_comm (dist y w) (dist x z)] using
      hbound x w y z⟩

private lemma dist_le_toReal_ediam_univ (htop : Metric.ediam (Set.univ : Set X) ≠ ⊤) (a b : X) :
    dist a b ≤ (Metric.ediam (Set.univ : Set X)).toReal := by
  rw [dist_edist]
  exact ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem (Set.mem_univ a) (Set.mem_univ b))

/-- Sharp universal half-diameter bound for `Metric.fourPointDefect`. -/
theorem fourPointDefect_le_half_ediam (x y z w : X) :
    ENNReal.ofReal (fourPointDefect x y z w) ≤ Metric.ediam (Set.univ : Set X) / 2 := by
  by_cases htop : Metric.ediam (Set.univ : Set X) = ⊤
  · rw [htop, ENNReal.top_div_of_ne_top (by simp)]; exact le_top
  · refine (ENNReal.ofReal_le_ofReal
      (fourPointDefect_le_half_of_dist_le (dist_le_toReal_ediam_univ htop) x y z w)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]

/-- Universal extended-diameter bound for `Metric.fourPointDefect`. -/
theorem fourPointDefect_le_ediam (x y z w : X) :
    ENNReal.ofReal (fourPointDefect x y z w) ≤ Metric.ediam (Set.univ : Set X) :=
  (fourPointDefect_le_half_ediam x y z w).trans ENNReal.half_le_self

/-- Sharp half-diameter bound for `Metric.fourPointDefect` on bounded pseudometric spaces. -/
theorem fourPointDefect_le_half_diam (hbdd : Bornology.IsBounded (Set.univ : Set X))
    (x y z w : X) : fourPointDefect x y z w ≤ Metric.diam (Set.univ : Set X) / 2 :=
  fourPointDefect_le_half_of_dist_le
    (fun a b ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ a) (Set.mem_univ b)) x y z w

/-- Diameter bound for `Metric.fourPointDefect` on bounded pseudometric spaces. -/
theorem fourPointDefect_le_diam (hbdd : Bornology.IsBounded (Set.univ : Set X)) (x y z w : X) :
    fourPointDefect x y z w ≤ Metric.diam (Set.univ : Set X) :=
  (fourPointDefect_le_half_diam hbdd x y z w).trans (half_le_self Metric.diam_nonneg)

private lemma exists_deficit_of_sums {x y z w : X} {r : Fin 3} {lam ε : ℝ} {a b : X}
    (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hεab : ε ≤ dist a b)
    (hr : fourPointSum x y z w r = lam - 2 * ε)
    (hother : ∀ i : Fin 3, i ≠ r → fourPointSum x y z w i = lam) :
    ∃ (lam' ε' : ℝ) (r' : Fin 3), 0 ≤ lam' ∧ 0 ≤ ε' ∧
      fourPointSum x y z w r' = lam' - 2 * ε' ∧
      (∀ i : Fin 3, i ≠ r' → fourPointSum x y z w i = lam') ∧
      ENNReal.ofReal ε' ≤ Metric.ediam (Set.univ : Set X) ∧
      (∀ D : ℝ, (∀ u v : X, dist u v ≤ D) → ε' ≤ D) :=
  ⟨lam, ε, r, hlam, hε, hr, hother,
    (ENNReal.ofReal_le_ofReal hεab).trans <| (edist_dist a b).symm ▸
      Metric.edist_le_ediam_of_mem (Set.mem_univ a) (Set.mem_univ b),
    fun _ hD ↦ hεab.trans (hD a b)⟩

/-- Zero-hyperbolicity three-sums deficit decomposition: in a Gromov $0$-hyperbolic space, for any
quadruple $(x, y, z, w)$ there exist $\lambda, \varepsilon \ge 0$ and $r \in \mathrm{Fin}\,3$ such
that $s_r = \lambda - 2\varepsilon$, the other two sums equal $\lambda$, and $\varepsilon$ is
bounded above by the diameter of $X$. -/
theorem IsDeltaHyperbolic.zero_three_sums_deficit (hX : IsDeltaHyperbolic X 0) (x y z w : X) :
    ∃ (lam ε : ℝ) (r : Fin 3), 0 ≤ lam ∧ 0 ≤ ε ∧
      fourPointSum x y z w r = lam - 2 * ε ∧
      (∀ i : Fin 3, i ≠ r → fourPointSum x y z w i = lam) ∧
      ENNReal.ofReal ε ≤ Metric.ediam (Set.univ : Set X) ∧
      (∀ D : ℝ, (∀ a b : X, dist a b ≤ D) → ε ≤ D) := by
  set s₀ := dist x y + dist z w; set s₁ := dist x z + dist y w; set s₂ := dist x w + dist y z
  have h0 : s₀ ≤ max s₁ s₂ := by
    simpa only [mul_zero, add_zero, dist_comm z y] using hX.four_point x z y w
  have h1 : s₁ ≤ max s₀ s₂ := by simpa only [mul_zero, add_zero] using hX.four_point x y z w
  have h2 : s₂ ≤ max s₀ s₁ := by
    simpa only [mul_zero, add_zero, dist_comm w z] using hX.four_point x y w z
  have hcase2 (h01 : s₀ = s₁) (h20 : s₂ ≤ s₀) :=
    exists_deficit_of_sums (x := x) (y := y) (z := z) (w := w) (r := 2) (lam := s₀)
      (ε := (s₀ - s₂) / 2) (a := y) (b := w)
      (add_nonneg dist_nonneg dist_nonneg) (div_nonneg (sub_nonneg.mpr h20) zero_le_two)
      (by linarith [dist_triangle x w y, dist_triangle z y w, dist_comm w y, dist_comm z y])
      (by simp only [fourPointSum_two]; ring)
      fun i hi ↦ match i with | 0 => rfl | 1 => h01.symm | 2 => absurd rfl hi
  rcases le_total s₀ s₁ with h01 | h10
  · rcases le_total s₀ s₂ with h02 | h20
    · have h12 : s₁ = s₂ := le_antisymm (by rwa [max_eq_right h02] at h1)
        (by rwa [max_eq_right h01] at h2)
      exact exists_deficit_of_sums (x := x) (y := y) (z := z) (w := w) (r := 0) (lam := s₁)
        (ε := (s₁ - s₀) / 2) (a := y) (b := z) (add_nonneg dist_nonneg dist_nonneg)
        (div_nonneg (sub_nonneg.mpr h01) zero_le_two)
        (by linarith [dist_triangle x y z, dist_triangle y z w])
        (by simp only [fourPointSum_zero]; ring)
        fun i hi ↦ match i with | 0 => absurd rfl hi | 1 => rfl | 2 => h12.symm
    · exact hcase2 (le_antisymm h01 (by rwa [max_eq_left h20] at h1)) h20
  · rcases le_total s₁ s₂ with h12 | h21
    · have h02 : s₀ = s₂ := le_antisymm (by rwa [max_eq_right h12] at h0)
        (by rwa [max_eq_left h10] at h2)
      exact exists_deficit_of_sums (x := x) (y := y) (z := z) (w := w) (r := 1) (lam := s₀)
        (ε := (s₀ - s₁) / 2) (a := y) (b := z) (add_nonneg dist_nonneg dist_nonneg)
        (div_nonneg (sub_nonneg.mpr h10) zero_le_two)
        (by linarith [dist_triangle x z y, dist_triangle z y w, dist_comm z y])
        (by simp only [fourPointSum_one]; ring)
        fun i hi ↦ match i with | 0 => rfl | 1 => absurd rfl hi | 2 => h02.symm
    · exact hcase2 (le_antisymm (by rwa [max_eq_left h21] at h0) h10) (h21.trans h10)

end FourPointDefect

/-! ### Section 2: Sharp Gromov Four-Point Hyperbolicity Constant -/

section FourPointConstExplicit

variable (X : Type*) [PseudoMetricSpace X]

/-- The sharp Gromov four-point hyperbolicity constant of $X$ in $[0, \infty]$, defined as the
supremum of `ENNReal.ofReal (fourPointDefect x y z w)` over all $x, y, z, w \in X$. -/
noncomputable def fourPointConst : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (z : X) (w : X), ENNReal.ofReal (fourPointDefect x y z w)

lemma fourPointConst_def :
    fourPointConst X =
      ⨆ (x : X) (y : X) (z : X) (w : X), ENNReal.ofReal (fourPointDefect x y z w) := rfl

end FourPointConstExplicit

section FourPointConstImplicit

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Every quadruple's four-point defect is bounded above by `Metric.fourPointConst X`. -/
theorem fourPointDefect_le_fourPointConst (x y z w : X) :
    ENNReal.ofReal (fourPointDefect x y z w) ≤ fourPointConst X :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le z (le_iSup (fun w ↦
    ENNReal.ofReal (fourPointDefect x y z w)) w)))

/-- Characterization of upper bounds on `Metric.fourPointConst X`. -/
theorem fourPointConst_le_iff {c : ℝ≥0∞} :
    fourPointConst X ≤ c ↔ ∀ x y z w : X, ENNReal.ofReal (fourPointDefect x y z w) ≤ c := by
  simp only [fourPointConst_def, iSup_le_iff]

/-- For every $\delta \ge 0$, `fourPointConst X ≤ ENNReal.ofReal δ` iff `IsDeltaHyperbolic X δ`. -/
theorem fourPointConst_le_ofReal_iff_isDeltaHyperbolic {δ : ℝ} (hδ : 0 ≤ δ) :
    fourPointConst X ≤ ENNReal.ofReal δ ↔ IsDeltaHyperbolic X δ := by
  rw [fourPointConst_le_iff, isDeltaHyperbolic_iff_four_point]
  simp only [ENNReal.ofReal_le_ofReal_iff hδ, fourPointDefect_le_iff, hδ, true_and]
  exact ⟨fun h x₁ x₂ x₃ x₄ ↦ (h x₁ x₂ x₃ x₄).2.1, fun h x y z w ↦
    ⟨by simpa only [dist_comm z y] using h x z y w, h x y z w,
      by simpa only [dist_comm w z] using h x y w z⟩⟩

/-- For every $\delta \ge 0$, `fourPointConst X ≤ ENNReal.ofReal δ` iff
`IsGromovHyperbolicWith δ X`. -/
theorem fourPointConst_le_ofReal_iff_isGromovHyperbolicWith {δ : ℝ} (hδ : 0 ≤ δ) :
    fourPointConst X ≤ ENNReal.ofReal δ ↔ IsGromovHyperbolicWith δ X := by
  rw [fourPointConst_le_ofReal_iff_isDeltaHyperbolic hδ, isDeltaHyperbolic_iff,
    isGromovHyperbolicWith_iff]

/-- Zero-hyperbolicity three-sums deficit decomposition phrased via `fourPointConst X = 0`. -/
theorem exists_deficit_of_fourPointConst_eq_zero (hX : fourPointConst X = 0) (x y z w : X) :
    ∃ (lam ε : ℝ) (r : Fin 3), 0 ≤ lam ∧ 0 ≤ ε ∧
      fourPointSum x y z w r = lam - 2 * ε ∧
      (∀ i : Fin 3, i ≠ r → fourPointSum x y z w i = lam) ∧
      ENNReal.ofReal ε ≤ Metric.ediam (Set.univ : Set X) ∧
      (∀ D : ℝ, (∀ a b : X, dist a b ≤ D) → ε ≤ D) :=
  ((fourPointConst_le_ofReal_iff_isDeltaHyperbolic le_rfl).mp
    (by simpa using hX.le)).zero_three_sums_deficit x y z w

/-- An isometry $f : X \to Y$ satisfies `fourPointConst X ≤ fourPointConst Y`. -/
theorem _root_.Isometry.fourPointConst_le {f : X → Y} (hf : Isometry f) :
    fourPointConst X ≤ fourPointConst Y :=
  fourPointConst_le_iff.mpr fun x y z w ↦ by
    simpa only [fourPointDefect_def, hf.dist_eq] using
      fourPointDefect_le_fourPointConst (f x) (f y) (f z) (f w)

/-- Isometric equivalences preserve `Metric.fourPointConst`. -/
theorem _root_.IsometryEquiv.fourPointConst_eq (e : X ≃ᵢ Y) :
    fourPointConst X = fourPointConst Y :=
  le_antisymm e.isometry.fourPointConst_le e.symm.isometry.fourPointConst_le

/-- Exhaustion continuity: if $s_0 \subseteq s_1 \subseteq \dots$ is monotone with union
`Set.univ`, then `fourPointConst X = ⨆ n, fourPointConst (s n)`. -/
theorem fourPointConst_eq_iSup_of_monotone_union {s : ℕ → Set X} (hmono : Monotone s)
    (hcov : ⋃ n, s n = Set.univ) : fourPointConst X = ⨆ n, fourPointConst (s n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ (Isometry.of_dist_eq (f := (Subtype.val : s n → X))
    fun _ _ ↦ rfl).fourPointConst_le)
  rw [fourPointConst_le_iff]; intro x y z w
  have hmem : ∀ p : X, ∃ n : ℕ, p ∈ s n := fun p ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ p)
  obtain ⟨nx, hnx⟩ := hmem x; obtain ⟨ny, hny⟩ := hmem y
  obtain ⟨nz, hnz⟩ := hmem z; obtain ⟨nw, hnw⟩ := hmem w
  let N : ℕ := max (max nx ny) (max nz nw)
  exact le_iSup_of_le N (fourPointDefect_le_fourPointConst
    (⟨x, hmono ((le_max_left nx ny).trans (le_max_left _ _)) hnx⟩ : s N)
    ⟨y, hmono ((le_max_right nx ny).trans (le_max_left _ _)) hny⟩
    ⟨z, hmono ((le_max_left nz nw).trans (le_max_right _ _)) hnz⟩
    ⟨w, hmono ((le_max_right nz nw).trans (le_max_right _ _)) hnw⟩)

end FourPointConstImplicit

section FourPointConstAfter

variable (X : Type*) [PseudoMetricSpace X]

/-- Infimum characterization of `fourPointConst X` over all $\delta$ with `IsDeltaHyperbolic X δ`.
-/
theorem fourPointConst_eq_iInf_isDeltaHyperbolic :
    fourPointConst X = ⨅ (δ : ℝ) (_ : IsDeltaHyperbolic X δ), ENNReal.ofReal δ := by
  refine le_antisymm (le_iInf₂ fun δ hδ ↦
    (fourPointConst_le_ofReal_iff_isDeltaHyperbolic hδ.nonneg).mpr hδ) ?_
  by_cases htop : fourPointConst X = ⊤
  · rw [htop]; exact le_top
  · have hδ_eq : ENNReal.ofReal (fourPointConst X).toReal = fourPointConst X :=
      ENNReal.ofReal_toReal htop
    exact (iInf₂_le _ ((fourPointConst_le_ofReal_iff_isDeltaHyperbolic ENNReal.toReal_nonneg).mp
      hδ_eq.ge)).trans_eq hδ_eq

/-- Set-infimum characterization of `Metric.fourPointConst X`. -/
theorem fourPointConst_eq_sInf_isDeltaHyperbolic :
    fourPointConst X = sInf (ENNReal.ofReal '' {δ : ℝ | IsDeltaHyperbolic X δ}) := by
  rw [fourPointConst_eq_iInf_isDeltaHyperbolic, sInf_image]; rfl

/-- `Metric.fourPointConst X = 0` holds iff $X$ is Gromov $0$-hyperbolic. -/
@[simp] theorem fourPointConst_eq_zero_iff : fourPointConst X = 0 ↔ IsDeltaHyperbolic X 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, fourPointConst_le_ofReal_iff_isDeltaHyperbolic
      le_rfl]

/-- Finiteness of `Metric.fourPointConst X` characterizes `Metric.IsGromovHyperbolicSpace X`. -/
theorem fourPointConst_lt_top_iff_isGromovHyperbolicSpace :
    fourPointConst X < ⊤ ↔ IsGromovHyperbolicSpace X := by
  rw [isGromovHyperbolicSpace_iff]
  exact ⟨fun hlt ↦ ⟨(fourPointConst X).toReal,
      (fourPointConst_le_ofReal_iff_isDeltaHyperbolic ENNReal.toReal_nonneg).mp
        (ENNReal.ofReal_toReal hlt.ne).ge⟩,
    fun ⟨_, hδ⟩ ↦ ((fourPointConst_le_ofReal_iff_isDeltaHyperbolic hδ.nonneg).mpr hδ).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Finiteness of `Metric.fourPointConst X` characterizes `Metric.IsGromovHyperbolic X`. -/
theorem fourPointConst_lt_top_iff_isGromovHyperbolic :
    fourPointConst X < ⊤ ↔ IsGromovHyperbolic X := by
  rw [fourPointConst_lt_top_iff_isGromovHyperbolicSpace, isGromovHyperbolicSpace_iff,
    isGromovHyperbolic_iff]
  exact exists_congr fun _ ↦ by rw [isDeltaHyperbolic_iff, isGromovHyperbolicWith_iff]

/-- Sharp universal half-diameter upper bound on `Metric.fourPointConst X`. -/
theorem fourPointConst_le_half_ediam : fourPointConst X ≤ Metric.ediam (Set.univ : Set X) / 2 :=
  fourPointConst_le_iff.mpr fun x y z w ↦ fourPointDefect_le_half_ediam x y z w

/-- Universal extended-diameter upper bound on `Metric.fourPointConst X`. -/
theorem fourPointConst_le_ediam : fourPointConst X ≤ Metric.ediam (Set.univ : Set X) :=
  (fourPointConst_le_half_ediam X).trans ENNReal.half_le_self

end FourPointConstAfter

/-! ### Section 3: Sharp Rips Slim-Triangle Hyperbolicity Constant -/

section RipsConstExplicit

variable (X : Type*) [PseudoMetricSpace X]

/-- The sharp Rips slim-triangle constant of $X$ in $[0, \infty]$: the infimum of
`ENNReal.ofReal δ` over all $\delta \in \mathbb{R}$ with `IsRipsHyperbolic X δ`. -/
noncomputable def ripsConst : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : IsRipsHyperbolic X δ), ENNReal.ofReal δ

lemma ripsConst_def :
    ripsConst X = ⨅ (δ : ℝ) (_ : IsRipsHyperbolic X δ), ENNReal.ofReal δ := rfl

end RipsConstExplicit

section RipsConstImplicit

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- If $X$ is Rips $\delta$-hyperbolic, then `Metric.ripsConst X ≤ ENNReal.ofReal δ`. -/
theorem ripsConst_le_of_isRipsHyperbolic {δ : ℝ} (h : IsRipsHyperbolic X δ) :
    ripsConst X ≤ ENNReal.ofReal δ := iInf₂_le δ h

/-- If `Metric.ripsConst X < ENNReal.ofReal δ`, then $X$ is Rips $\delta$-hyperbolic. -/
theorem isRipsHyperbolic_of_ripsConst_lt {δ : ℝ} (h : ripsConst X < ENNReal.ofReal δ) :
    IsRipsHyperbolic X δ := by
  rw [ripsConst_def, iInf_lt_iff] at h
  obtain ⟨δ', h'⟩ := h; rw [iInf_lt_iff] at h'; obtain ⟨hδ', hlt⟩ := h'
  exact hδ'.mono ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ'.nonneg).mp hlt).le

private lemma exists_dist_le_of_infDist_le_geodesicUnion {a b c d : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : TauCeti.IsGeodesicSegment γ₁ a b) (h₂ : TauCeti.IsGeodesicSegment γ₂ c d)
    (p : X) {δ : ℝ} (hinf : Metric.infDist p (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1) ≤ δ) :
    ∃ q ∈ γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1, dist p q ≤ δ := by
  obtain ⟨q, hq, heq⟩ := ((isCompact_Icc.image_of_continuousOn h₁.continuousOn).union
    (isCompact_Icc.image_of_continuousOn h₂.continuousOn)).exists_infDist_eq_dist
    ⟨γ₁ 0, Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩⟩ p
  exact ⟨q, hq, heq ▸ hinf⟩

/-- Attainment of the Rips infimum without properness: for every $\delta \ge 0$,
`IsRipsHyperbolic X δ ↔ ripsConst X ≤ ENNReal.ofReal δ`. -/
theorem isRipsHyperbolic_iff_ripsConst_le {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRipsHyperbolic X δ ↔ ripsConst X ≤ ENNReal.ofReal δ := by
  refine ⟨ripsConst_le_of_isRipsHyperbolic, fun hle ↦ ?_⟩
  have heps : ∀ ε > 0, IsRipsHyperbolic X (δ + ε) := fun ε hε ↦
    isRipsHyperbolic_of_ripsConst_lt <| hle.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ).mpr (lt_add_of_pos_right δ hε))
  rw [isRipsHyperbolic_iff]
  refine ⟨hδ, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
  rw [isSlimGeodesicTriangle_iff]
  refine ⟨hδ, fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxz hyz (γxy t)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_),
    fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxy hxz (γyz t)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_),
    fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxy hyz (γxz t)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
  · obtain ⟨q, hq, hd⟩ := ((heps ε hε).2 x y z γxy γyz γxz hxy hyz hxz).2.1 t ht
    exact (Metric.infDist_le_dist_of_mem hq).trans hd
  · obtain ⟨q, hq, hd⟩ := ((heps ε hε).2 x y z γxy γyz γxz hxy hyz hxz).2.2.1 t ht
    exact (Metric.infDist_le_dist_of_mem hq).trans hd
  · obtain ⟨q, hq, hd⟩ := ((heps ε hε).2 x y z γxy γyz γxz hxy hyz hxz).2.2.2 t ht
    exact (Metric.infDist_le_dist_of_mem hq).trans hd

/-- Bigon lower bound: if $\gamma_1, \gamma_2$ are geodesic segments from $a$ to $b$ and
$\gamma_1(t)$ stays at distance $\ge r$ from $\gamma_2([0, 1])$, then
`ENNReal.ofReal r ≤ ripsConst X`. -/
theorem le_ripsConst_of_bigon {a b : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : TauCeti.IsGeodesicSegment γ₁ a b) (h₂ : TauCeti.IsGeodesicSegment γ₂ a b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : ∀ s ∈ Set.Icc (0 : ℝ) 1, r ≤ dist (γ₁ t) (γ₂ s)) : ENNReal.ofReal r ≤ ripsConst X := by
  rw [ripsConst_def]; refine le_iInf₂ fun δ hδ ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨q, ⟨s, hs, rfl⟩ | ⟨s, _, rfl⟩, hd⟩ :=
    (hδ.2 a b b γ₁ (fun _ ↦ b) γ₂ h₁ (TauCeti.isGeodesicSegment_const b) h₂).2.1 t ht
  · exact (hr s hs).trans hd
  · exact (h₂.target.symm ▸ hr 1 (Set.right_mem_Icc.mpr zero_le_one)).trans hd

private lemma isRipsHyperbolic_half_of_dist_le {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ a b : X, dist a b ≤ D) : IsRipsHyperbolic X (D / 2) := by
  have hedge : ∀ {u v : X} {γ : ℝ → X}, TauCeti.IsGeodesicSegment γ u v →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) u ≤ D / 2 ∨ dist (γ t) v ≤ D / 2 := by
    intro u v γ hγ t ht
    have hsum : dist (γ t) u + dist (γ t) v = dist u v := by
      rw [dist_comm (γ t) u, hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
    by_contra h; push Not at h; linarith [hD u v]
  rw [isRipsHyperbolic_iff]
  refine ⟨div_nonneg hD_nn zero_le_two, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  rw [isSlimGeodesicTriangle_iff]
  refine ⟨div_nonneg hD_nn zero_le_two,
    fun t ht ↦ (hedge hxy t ht).elim (fun h ↦ ⟨x, Or.inl ⟨0, h0I, hxz.source⟩, h⟩)
      (fun h ↦ ⟨y, Or.inr ⟨0, h0I, hyz.source⟩, h⟩),
    fun t ht ↦ (hedge hyz t ht).elim (fun h ↦ ⟨y, Or.inl ⟨1, h1I, hxy.target⟩, h⟩)
      (fun h ↦ ⟨z, Or.inr ⟨1, h1I, hxz.target⟩, h⟩),
    fun t ht ↦ (hedge hxz t ht).elim (fun h ↦ ⟨x, Or.inl ⟨0, h0I, hxy.source⟩, h⟩)
      (fun h ↦ ⟨z, Or.inr ⟨1, h1I, hyz.target⟩, h⟩)⟩

/-- Half-diameter upper bound for `Metric.ripsConst` on bounded pseudometric spaces. -/
theorem ripsConst_le_half_diam (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    ripsConst X ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X) / 2) :=
  ripsConst_le_of_isRipsHyperbolic (isRipsHyperbolic_half_of_dist_le Metric.diam_nonneg
    fun a b ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ a) (Set.mem_univ b))

/-- Pullback of Rips $\delta$-hyperbolicity along an isometry $f : X \to Y$. -/
theorem _root_.Isometry.isRipsHyperbolic {f : X → Y} (hf : Isometry f) {δ : ℝ}
    (hY : IsRipsHyperbolic Y δ) : IsRipsHyperbolic X δ := by
  rw [isRipsHyperbolic_iff]; refine ⟨hY.nonneg, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
  have htri := hY.2 (f x) (f y) (f z) (f ∘ γxy) (f ∘ γyz) (f ∘ γxz)
    (hxy.comp_isometry hf) (hyz.comp_isometry hf) (hxz.comp_isometry hf)
  have hpull : ∀ {γ₁ γ₂ : ℝ → X} {p : X},
      (∃ q ∈ (f ∘ γ₁) '' Set.Icc 0 1 ∪ (f ∘ γ₂) '' Set.Icc 0 1, dist (f p) q ≤ δ) →
      ∃ q ∈ γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1, dist p q ≤ δ := by
    rintro γ₁ γ₂ p ⟨q, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hd⟩
    · exact ⟨γ₁ s, Or.inl ⟨s, hs, rfl⟩, (hf.dist_eq p (γ₁ s)) ▸ hd⟩
    · exact ⟨γ₂ s, Or.inr ⟨s, hs, rfl⟩, (hf.dist_eq p (γ₂ s)) ▸ hd⟩
  rw [isSlimGeodesicTriangle_iff]
  exact ⟨hY.nonneg, fun t ht ↦ hpull (htri.2.1 t ht),
    fun t ht ↦ hpull (htri.2.2.1 t ht), fun t ht ↦ hpull (htri.2.2.2 t ht)⟩

/-- An isometry $f : X \to Y$ satisfies `Metric.ripsConst X ≤ Metric.ripsConst Y`. -/
theorem _root_.Isometry.ripsConst_le {f : X → Y} (hf : Isometry f) :
    ripsConst X ≤ ripsConst Y := by
  rw [ripsConst_def]
  exact le_iInf₂ fun _ hδ ↦ ripsConst_le_of_isRipsHyperbolic (hf.isRipsHyperbolic hδ)

/-- Isometric equivalences preserve `Metric.ripsConst`. -/
theorem _root_.IsometryEquiv.ripsConst_eq (e : X ≃ᵢ Y) : ripsConst X = ripsConst Y :=
  le_antisymm e.isometry.ripsConst_le e.symm.isometry.ripsConst_le

end RipsConstImplicit

section RipsConstAfter

variable (X : Type*) [PseudoMetricSpace X]

/-- `Metric.ripsConst X = 0` holds iff $X$ is Rips $0$-hyperbolic. -/
@[simp] theorem ripsConst_eq_zero_iff : ripsConst X = 0 ↔ IsRipsHyperbolic X 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, isRipsHyperbolic_iff_ripsConst_le le_rfl]

/-- Finiteness of `ripsConst X` holds iff $X$ is Rips $\delta$-hyperbolic for some $\delta$. -/
theorem ripsConst_lt_top_iff_exists_isRipsHyperbolic :
    ripsConst X < ⊤ ↔ ∃ δ : ℝ, IsRipsHyperbolic X δ :=
  ⟨fun hlt ↦ ⟨(ripsConst X).toReal, (isRipsHyperbolic_iff_ripsConst_le ENNReal.toReal_nonneg).mpr
      (ENNReal.ofReal_toReal hlt.ne).ge⟩,
    fun ⟨_, hδ⟩ ↦ (ripsConst_le_of_isRipsHyperbolic hδ).trans_lt ENNReal.ofReal_lt_top⟩

/-- On any geodesic space, `ripsConst X < ⊤` characterizes `IsGromovHyperbolicSpace X`. -/
theorem ripsConst_lt_top_iff_isGromovHyperbolicSpace [TauCeti.IsGeodesicSpace X] :
    ripsConst X < ⊤ ↔ IsGromovHyperbolicSpace X :=
  (ripsConst_lt_top_iff_exists_isRipsHyperbolic X).trans
    (isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic X).symm

private lemma image_reverse_Icc_eq {α : Type*} (γ : ℝ → α) :
    (fun s ↦ γ (1 - s)) '' Set.Icc (0 : ℝ) 1 = γ '' Set.Icc (0 : ℝ) 1 := by
  ext q
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, h⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, by simpa using h⟩⟩

/-- Pointwise `Metric.infDist` supremum characterization of `Metric.ripsConst X`. -/
theorem ripsConst_eq_iSup_infDist :
    ripsConst X =
      ⨆ (x : X) (y : X) (z : X) (γxy : ℝ → X) (γyz : ℝ → X) (γxz : ℝ → X)
        (_ : TauCeti.IsGeodesicSegment γxy x y) (_ : TauCeti.IsGeodesicSegment γyz y z)
        (_ : TauCeti.IsGeodesicSegment γxz x z) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
        ENNReal.ofReal (Metric.infDist (γxy t) (γxz '' Set.Icc 0 1 ∪ γyz '' Set.Icc 0 1)) := by
  set S : ℝ≥0∞ :=
    ⨆ (x : X) (y : X) (z : X) (γxy : ℝ → X) (γyz : ℝ → X) (γxz : ℝ → X)
      (_ : TauCeti.IsGeodesicSegment γxy x y) (_ : TauCeti.IsGeodesicSegment γyz y z)
      (_ : TauCeti.IsGeodesicSegment γxz x z) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
      ENNReal.ofReal (Metric.infDist (γxy t) (γxz '' Set.Icc 0 1 ∪ γyz '' Set.Icc 0 1))
  refine le_antisymm ?_ ?_
  · by_cases htop : S = ⊤
    · rw [htop]; exact le_top
    · set δ : ℝ := S.toReal
      have hδ_eq : ENNReal.ofReal δ = S := ENNReal.ofReal_toReal htop
      have hbound : ∀ (a b c : X) (γab γbc γac : ℝ → X),
          TauCeti.IsGeodesicSegment γab a b → TauCeti.IsGeodesicSegment γbc b c →
          TauCeti.IsGeodesicSegment γac a c → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Metric.infDist (γab t) (γac '' Set.Icc 0 1 ∪ γbc '' Set.Icc 0 1) ≤ δ :=
        fun a b c γab γbc γac hab hbc hac t ht ↦
          (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp <| hδ_eq.symm ▸
            le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le c (le_iSup_of_le γab
              (le_iSup_of_le γbc (le_iSup_of_le γac (le_iSup_of_le hab (le_iSup_of_le hbc
                (le_iSup_of_le hac (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))))))))
      have hrips : IsRipsHyperbolic X δ := by
        rw [isRipsHyperbolic_iff]
        refine ⟨ENNReal.toReal_nonneg, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
        rw [isSlimGeodesicTriangle_iff]
        refine ⟨ENNReal.toReal_nonneg,
          fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxz hyz (γxy t)
            (hbound x y z γxy γyz γxz hxy hyz hxz t ht),
          fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxy hxz (γyz t) ?_,
          fun t ht ↦ exists_dist_le_of_infDist_le_geodesicUnion hxy hyz (γxz t) ?_⟩
        · simpa only [image_reverse_Icc_eq] using
            hbound y z x γyz (fun s ↦ γxz (1 - s)) (fun s ↦ γxy (1 - s))
              hyz hxz.reverse hxy.reverse t ht
        · simpa only [image_reverse_Icc_eq] using
            hbound x z y γxz (fun s ↦ γyz (1 - s)) γxy hxz hyz.reverse hxy t ht
      exact (ripsConst_le_of_isRipsHyperbolic hrips).trans_eq hδ_eq
  · simp only [S, iSup_le_iff, ripsConst_def]
    intro x y z γxy γyz γxz hxy hyz hxz t ht
    refine le_iInf₂ fun δ hδ ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨q, hq, hd⟩ := (hδ.2 x y z γxy γyz γxz hxy hyz hxz).2.1 t ht
    exact (Metric.infDist_le_dist_of_mem hq).trans hd

/-- Sharp universal half-diameter upper bound: `ripsConst X ≤ ediam Set.univ / 2`. -/
theorem ripsConst_le_half_ediam : ripsConst X ≤ Metric.ediam (Set.univ : Set X) / 2 := by
  by_cases htop : Metric.ediam (Set.univ : Set X) = ⊤
  · rw [htop, ENNReal.top_div_of_ne_top (by simp)]; exact le_top
  · refine (ripsConst_le_of_isRipsHyperbolic (isRipsHyperbolic_half_of_dist_le
      ENNReal.toReal_nonneg (dist_le_toReal_ediam_univ htop))).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]

/-- Bridson--Haefliger comparison: `ripsConst X ≤ 4 * fourPointConst X`. -/
theorem ripsConst_le_four_mul_fourPointConst : ripsConst X ≤ 4 * fourPointConst X := by
  by_cases htop : fourPointConst X = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  · have hδ_eq : ENNReal.ofReal (fourPointConst X).toReal = fourPointConst X :=
      ENNReal.ofReal_toReal htop
    have hδ_hyp : IsDeltaHyperbolic X (fourPointConst X).toReal :=
      (fourPointConst_le_ofReal_iff_isDeltaHyperbolic ENNReal.toReal_nonneg).mp hδ_eq.ge
    refine (ripsConst_le_of_isRipsHyperbolic hδ_hyp.isThinHyperbolic.isRipsHyperbolic).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hδ_eq]

/-- Bridson--Haefliger comparison on geodesic spaces: `fourPointConst X ≤ 4 * ripsConst X`. -/
theorem fourPointConst_le_four_mul_ripsConst [TauCeti.IsGeodesicSpace X] :
    fourPointConst X ≤ 4 * ripsConst X := by
  by_cases htop : ripsConst X = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  · have hδ_eq : ENNReal.ofReal (ripsConst X).toReal = ripsConst X := ENNReal.ofReal_toReal htop
    have hfp : IsDeltaHyperbolic X (4 * (ripsConst X).toReal) :=
      ((isRipsHyperbolic_iff_ripsConst_le ENNReal.toReal_nonneg).mpr hδ_eq.ge).isDeltaHyperbolic
    refine ((fourPointConst_le_ofReal_iff_isDeltaHyperbolic hfp.nonneg).mpr hfp).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hδ_eq]

end RipsConstAfter

/-! ### Section 4: Zero-Hyperbolicity of Metric Trees -/

section RealTreeZero

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Every metric tree ($\mathbb{R}$-tree) is Gromov $0$-hyperbolic. -/
theorem IsRealTree.isDeltaHyperbolic_zero : IsDeltaHyperbolic T 0 :=
  isDeltaHyperbolic_iff.mpr
    ⟨le_rfl, fun w x y z ↦ by simpa only [sub_zero] using IsRealTree.min_le_gromovProduct w x y z⟩

/-- Every metric tree has sharp Gromov four-point constant equal to $0$. -/
@[simp] theorem IsRealTree.fourPointConst_eq_zero : fourPointConst T = 0 :=
  (fourPointConst_eq_zero_iff T).mpr IsRealTree.isDeltaHyperbolic_zero

/-- Every metric tree is Rips $0$-hyperbolic. -/
theorem IsRealTree.isRipsHyperbolic_zero : IsRipsHyperbolic T 0 := by
  simpa only [mul_zero] using
    (IsRealTree.isDeltaHyperbolic_zero (T := T)).isThinHyperbolic.isRipsHyperbolic

/-- Every metric tree has sharp Rips slim-triangle constant equal to $0$. -/
@[simp] theorem IsRealTree.ripsConst_eq_zero : ripsConst T = 0 :=
  (ripsConst_eq_zero_iff T).mpr IsRealTree.isRipsHyperbolic_zero

end RealTreeZero

end Metric

/-! ### Section 5: Zero-Hyperbolicity of Weighted and Unweighted Combinatorial Trees -/

namespace SimpleGraph

section TreeZeroHyperbolic

variable {V : Type*} {T : SimpleGraph V}

/-- In a tree `T` with nonnegative edge weights `w`, the weighted walk distance between `u` and `v`
is attained by the unique simple path `hT.uniquePath u v`. -/
theorem IsTree.weightedDist_eq_weight_uniquePath (hT : T.IsTree) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) (u v : V) :
    T.weightedDist w u v = (hT.uniquePath u v).weight w := by
  classical
  refine le_antisymm (weightedDist_le_weight hw (hT.uniquePath u v)) ?_
  rw [weightedDist_def]
  refine le_csInf ⟨(hT.uniquePath u v).weight w, hT.uniquePath u v, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact (hT.uniquePath_eq_of_isPath p.bypass_isPath) ▸ p.weight_bypass_le hw

private lemma isPath_append_of_adj_notMem_uniquePath (hT : T.IsTree) {x v y z : V}
    (hadj : T.Adj x v) {p' : T.Walk v y} (hp : (Walk.cons hadj p').IsPath)
    (hvz : v ∉ (hT.uniquePath x z).support) :
    ((Walk.cons hadj p').reverse.append (hT.uniquePath x z)).IsPath := by
  classical
  set p : T.Walk x y := Walk.cons hadj p'; set q : T.Walk x z := hT.uniquePath x z
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.reverse.support_nodup, (hT.uniquePath_isPath x z).support_nodup.tail,
    fun u hu u' hu' hEq ↦ ?_⟩
  subst hEq
  have hq_supp : q.support = x :: q.support.tail := by
    cases hq0 : q with | nil => simp [Walk.support_nil] | cons _ _ => simp [Walk.support_cons]
  have hux : u ≠ x := fun hEqx ↦ by
    have hnd := (hT.uniquePath_isPath x z).support_nodup
    rw [hq_supp, List.nodup_cons] at hnd; exact hnd.1 (hEqx ▸ hu')
  have hu_q : u ∈ q.support := by rw [hq_supp]; exact List.mem_cons_of_mem x hu'
  have hu_p' : u ∈ p'.support := by
    rw [Walk.support_reverse, List.mem_reverse] at hu
    simpa only [p, Walk.support_cons, List.mem_cons, hux, false_or] using hu
  have hxv_child : hT.IsChild x x v := (hT.isChild_def x x v).mpr ⟨hadj, hT.isAncestor_root x v⟩
  have huv : u ∈ hT.sector x v := by
    rw [hT.mem_sector_iff, hT.isAncestor_def,
      ← hT.uniquePath_eq_of_isPath (hp.takeUntil (List.mem_cons_of_mem x hu_p'))]
    have hcons : (Walk.cons hadj p').takeUntil u (List.mem_cons_of_mem x hu_p') =
        Walk.cons hadj (p'.takeUntil u hu_p') := by simp [Walk.takeUntil, hux.symm]
    rw [hcons, Walk.support_cons]; exact List.mem_cons_of_mem x (Walk.start_mem_support _)
  obtain ⟨c, ⟨hxc, huc⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := x)).mp ⟨hT.isAncestor_root x u, hux⟩
  have hcv : c = v := by_contra fun hne ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hxc hxv_child hne) huc huv
  exact hvz ((hT.isAncestor_def x v z).mp (hT.isAncestor_trans (hcv ▸ huc) hu_q))

private lemma exists_median_of_isPath (hT : T.IsTree) :
    ∀ {x y : V} (p : T.Walk x y), p.IsPath → ∀ z : V,
      ∃ m : V, m ∈ p.support ∧ m ∈ (hT.uniquePath x z).support ∧ m ∈ (hT.uniquePath y z).support
  | x, _, .nil, _, _ =>
    ⟨x, Walk.start_mem_support _, Walk.start_mem_support _, Walk.start_mem_support _⟩
  | x, y, .cons (v := v) hadj p', hp, z => by
    by_cases hv : v ∈ (hT.uniquePath x z).support
    · obtain ⟨m, hmp', hmvz, hmyz⟩ := exists_median_of_isPath hT p' hp.of_cons z
      refine ⟨m, List.mem_cons_of_mem x hmp', ?_, hmyz⟩
      rw [← hT.uniquePath_append_of_mem_support hv]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hmvz)
    · refine ⟨x, Walk.start_mem_support _, Walk.start_mem_support _, ?_⟩
      rw [← hT.uniquePath_eq_of_isPath (isPath_append_of_adj_notMem_uniquePath hT hadj hp hv)]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support _))

/-- Tree tripod/median existence: for any three vertices $x, y, z$ in a tree $T$, there exists a
vertex $m$ lying simultaneously on the unique paths $x \leadsto y$, $x \leadsto z$, and
$y \leadsto z$. -/
theorem IsTree.exists_median_uniquePath (hT : T.IsTree) (x y z : V) :
    ∃ m : V, m ∈ (hT.uniquePath x y).support ∧ m ∈ (hT.uniquePath x z).support ∧
      m ∈ (hT.uniquePath y z).support :=
  exists_median_of_isPath hT (hT.uniquePath x y) (hT.uniquePath_isPath x y) z

/-- Exact $0$-hyperbolic four-point inequality for weighted walk distance on an arbitrary tree
(finite or infinite) with nonnegative symmetric edge weights. -/
theorem IsTree.weightedDist_four_point (hT : T.IsTree) {w : V → V → ℝ}
    (hw_nn : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w a b) (hw_symm : ∀ a b : V, w a b = w b a)
    (x y z u : V) :
    T.weightedDist w x y + T.weightedDist w z u ≤
      max (T.weightedDist w x z + T.weightedDist w y u)
        (T.weightedDist w x u + T.weightedDist w y z) := by
  have hadd : ∀ {a b c : V}, b ∈ (hT.uniquePath a c).support →
      T.weightedDist w a b + T.weightedDist w b c = T.weightedDist w a c := fun hb ↦ by
    rw [hT.weightedDist_eq_weight_uniquePath hw_nn, hT.weightedDist_eq_weight_uniquePath hw_nn,
      hT.weightedDist_eq_weight_uniquePath hw_nn, ← Walk.weight_append,
      hT.uniquePath_append_of_mem_support hb]
  obtain ⟨m, hmxy, hmxz, hmyz⟩ := hT.exists_median_uniquePath x y z
  obtain ⟨p, hpxy, hpxu, hpyu⟩ := hT.exists_median_uniquePath x y u
  have hd_xy_m := hadd hmxy; have hd_xz_m := hadd hmxz; have hd_yz_m := hadd hmyz
  have hd_xy_p := hadd hpxy; have hd_xu_p := hadd hpxu; have hd_yu_p := hadd hpyu
  have htri_zu : T.weightedDist w z u ≤
      T.weightedDist w z m + T.weightedDist w m p + T.weightedDist w p u := by
    linarith [weightedDist_triangle hT.connected hw_nn z m u,
      weightedDist_triangle hT.connected hw_nn m p u]
  rw [← hT.uniquePath_append_of_mem_support hmxy] at hpxy
  rcases (Walk.mem_support_append_iff _ _).mp hpxy with hpxm | hpmy
  · refine le_max_of_le_left ?_
    linarith [hadd hpxm, T.weightedDist_symm hw_symm m z, T.weightedDist_symm hw_symm m p,
      T.weightedDist_symm hw_symm p y]
  · refine le_max_of_le_right ?_
    linarith [hadd hpmy, T.weightedDist_symm hw_symm m z, T.weightedDist_symm hw_symm m y,
      T.weightedDist_symm hw_symm y m]

/-- Every locally finite tree with positive symmetric edge weights is Gromov $0$-hyperbolic in its
intrinsic weighted walk metric. -/
theorem IsTree.isDeltaHyperbolic_weightedMetric_zero [T.LocallyFinite] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Metric.IsDeltaHyperbolic (T.WeightedMetric w hT.connected hw) 0 := by
  rw [Metric.isDeltaHyperbolic_iff_four_point]; refine ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  simp only [mul_zero, add_zero, WeightedMetric.dist_eq]
  simpa only [T.weightedDist_symm hw.symm x₃.val x₂.val] using
    hT.weightedDist_four_point (fun _ _ h ↦ hw.nonneg h) hw.symm x₁.val x₃.val x₂.val x₄.val

/-- Every locally finite tree with positive symmetric edge weights has sharp Gromov four-point
constant equal to $0$. -/
@[simp] theorem IsTree.fourPointConst_weightedMetric_eq_zero [T.LocallyFinite] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Metric.fourPointConst (T.WeightedMetric w hT.connected hw) = 0 :=
  (Metric.fourPointConst_eq_zero_iff _).mpr (hT.isDeltaHyperbolic_weightedMetric_zero hw)

/-- Every tree (finite or infinite, without local finiteness) equipped with its unit-edge graph
distance `SimpleGraph.WithGraphDist` is Gromov $0$-hyperbolic. -/
theorem IsTree.isDeltaHyperbolic_withGraphDist_zero [Fact T.Connected] (hT : T.IsTree) :
    Metric.IsDeltaHyperbolic T.WithGraphDist 0 := by
  have hlen : ∀ {u v : V} (p : T.Walk u v), p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
    intro u v p; induction p with | nil => simp | cons _ _ ih => simp [ih, add_comm]
  have hw_eq : ∀ u v : V, T.weightedDist (fun _ _ ↦ (1 : ℝ)) u v = T.realDist u v := fun u v ↦ by
    rw [hT.weightedDist_eq_weight_uniquePath (fun _ _ _ ↦ zero_le_one), hlen,
      hT.uniquePath_length_eq_dist, realDist_def]
  rw [Metric.isDeltaHyperbolic_iff_four_point]; refine ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  simp only [mul_zero, add_zero, dist_withGraphDist, ← hw_eq]
  simpa only [T.weightedDist_symm (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x₃.toVert x₂.toVert]
    using hT.weightedDist_four_point (w := fun _ _ ↦ (1 : ℝ))
      (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) x₁.toVert x₃.toVert x₂.toVert x₄.toVert

/-- Every tree (finite or infinite) equipped with its unit-edge graph distance has sharp Gromov
four-point constant equal to $0$. -/
@[simp] theorem IsTree.fourPointConst_withGraphDist_eq_zero [Fact T.Connected] (hT : T.IsTree) :
    Metric.fourPointConst T.WithGraphDist = 0 :=
  (Metric.fourPointConst_eq_zero_iff _).mpr hT.isDeltaHyperbolic_withGraphDist_zero

end TreeZeroHyperbolic

end SimpleGraph

/-! ### Section 6: Concrete Zero, Infinite, and Sharp Nonzero Witnesses -/

namespace Metric

section Witnesses

/-- The real line $\mathbb{R}$ has sharp Gromov four-point constant $0$. -/
theorem fourPointConst_real : fourPointConst ℝ = 0 :=
  (fourPointConst_eq_zero_iff ℝ).mpr isDeltaHyperbolic_real_zero

/-- The real line $\mathbb{R}$ has sharp Rips slim-triangle constant $0$. -/
theorem ripsConst_real : ripsConst ℝ = 0 :=
  (ripsConst_eq_zero_iff ℝ).mpr isRipsHyperbolic_real_zero

/-- The Euclidean plane $\mathbb{R}^2$ has infinite sharp Gromov four-point constant. -/
@[simp] theorem fourPointConst_euclidean_fin_two :
    fourPointConst (EuclideanSpace ℝ (Fin 2)) = ⊤ :=
  by_contra fun hne ↦ not_isGromovHyperbolicSpace_euclidean_fin_two <|
    (fourPointConst_lt_top_iff_isGromovHyperbolicSpace _).mp (lt_top_iff_ne_top.mpr hne)

/-- The Euclidean plane $\mathbb{R}^2$ has infinite sharp Rips slim-triangle constant. -/
@[simp] theorem ripsConst_euclidean_fin_two : ripsConst (EuclideanSpace ℝ (Fin 2)) = ⊤ :=
  by_contra fun hne ↦ not_isGromovHyperbolicSpace_euclidean_fin_two <|
    (ripsConst_lt_top_iff_isGromovHyperbolicSpace _).mp (lt_top_iff_ne_top.mpr hne)

/-- Concrete finite four-point witness with sharp nonzero constant: the four-point diamond
$\{(-1, 0), (1, 0), (0, -1), (0, 1)\} \subseteq \mathbb{R} \times \mathbb{R}$ (with the
$\ell^\infty$ metric) has diameter $2$ and `Metric.fourPointConst = 1`, proving sharpness of
`Metric.fourPointConst_le_half_ediam`. -/
theorem fourPointConst_diamond_eq_one :
    fourPointConst
      ({((-1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (-1 : ℝ)), ((0 : ℝ), (1 : ℝ))} :
        Set (ℝ × ℝ)) = 1 := by
  set S : Set (ℝ × ℝ) := {(-1, 0), (1, 0), (0, -1), (0, 1)}
  have hdiam : ∀ a b : S, dist a b ≤ 2 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hc : ∀ p ∈ S, |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by rintro p (rfl | rfl | rfl | rfl) <;> norm_num
    obtain ⟨ha1, ha2⟩ := hc a ha; obtain ⟨hb1, hb2⟩ := hc b hb
    change max |a.1 - b.1| |a.2 - b.2| ≤ 2
    exact max_le ((abs_sub a.1 b.1).trans (by linarith)) ((abs_sub a.2 b.2).trans (by linarith))
  have hle : fourPointConst S ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, fourPointConst_le_iff]
    intro x y z w
    exact ENNReal.ofReal_le_ofReal (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      fourPointDefect_le_half_of_dist_le hdiam x y z w)
  let p₁ : S := ⟨(-1, 0), by simp [S]⟩; let p₂ : S := ⟨(1, 0), by simp [S]⟩
  let p₃ : S := ⟨(0, -1), by simp [S]⟩; let p₄ : S := ⟨(0, 1), by simp [S]⟩
  have hdef : fourPointDefect p₁ p₂ p₃ p₄ = 1 := by
    rw [fourPointDefect_def]
    simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, p₁, p₂, p₃, p₄]; norm_num
  exact le_antisymm hle
    (by simpa only [hdef, ENNReal.ofReal_one] using fourPointDefect_le_fourPointConst p₁ p₂ p₃ p₄)

private lemma dist_unitSquare_le_one
    (a b : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ))) : dist a b ≤ 1 := by
  change max |a.val.1 - b.val.1| |a.val.2 - b.val.2| ≤ 1
  exact max_le
    (abs_le.mpr ⟨by linarith [a.property.1.1, b.property.1.2], by linarith [a.property.1.2,
        b.property.1.1]⟩)
    (abs_le.mpr ⟨by linarith [a.property.2.1, b.property.2.2], by linarith [a.property.2.2,
        b.property.2.1]⟩)

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R} \times \mathbb{R}$ (with the $\ell^\infty$
metric) has sharp Gromov four-point constant $1/2$. -/
theorem fourPointConst_unitSquare_eq_half :
    fourPointConst (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =
      ENNReal.ofReal (1 / 2) := by
  set Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hle : fourPointConst Q ≤ ENNReal.ofReal (1 / 2) := fourPointConst_le_iff.mpr fun x y z w ↦
    ENNReal.ofReal_le_ofReal (fourPointDefect_le_half_of_dist_le dist_unitSquare_le_one x y z w)
  let p₁ : Q := ⟨(0, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  let p₂ : Q := ⟨(1, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  let p₃ : Q := ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  let p₄ : Q := ⟨(1 / 2, 1), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hdef : fourPointDefect p₁ p₂ p₃ p₄ = 1 / 2 := by
    rw [fourPointDefect_def]
    simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, p₁, p₂, p₃, p₄]; norm_num
  exact le_antisymm hle (hdef ▸ fourPointDefect_le_fourPointConst p₁ p₂ p₃ p₄)

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R} \times \mathbb{R}$ (with the $\ell^\infty$
metric) has sharp Rips slim-triangle constant $1/2$, proving sharpness of both
`Metric.ripsConst_le_half_ediam` and `Metric.le_ripsConst_of_bigon`. -/
theorem ripsConst_unitSquare_eq_half :
    ripsConst (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) = ENNReal.ofReal (1 / 2) := by
  set Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hle : ripsConst Q ≤ ENNReal.ofReal (1 / 2) := ripsConst_le_of_isRipsHyperbolic
    (isRipsHyperbolic_half_of_dist_le zero_le_one dist_unitSquare_le_one)
  let a : Q := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  let b : Q := ⟨(1, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hdab : dist a b = 1 := by
    simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, a, b]; norm_num
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hcm : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hce : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let γ₁ : ℝ → Q := fun t ↦ ⟨(clamp t, 0), hcm t, ⟨le_rfl, zero_le_one⟩⟩
  let γ₂ : ℝ → Q := fun t ↦ ⟨(clamp t, min (clamp t) (1 - clamp t)), hcm t,
    ⟨le_min (hcm t).1 (sub_nonneg.mpr (hcm t).2), (min_le_left _ _).trans (hcm t).2⟩⟩
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ a b :=
    { source := Subtype.ext (by simp [γ₁, a, clamp]), target := Subtype.ext (by simp [γ₁, b, clamp])
      dist_eq := fun s hs t ht ↦ by
        rw [hdab, mul_one]; simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, γ₁]
        rw [hce s hs, hce t ht, sub_self, abs_zero, max_eq_left (abs_nonneg _)] }
  have hγ₂ : TauCeti.IsGeodesicSegment γ₂ a b :=
    { source := Subtype.ext (by simp [γ₂, a, clamp]), target := Subtype.ext (by simp [γ₂, b, clamp])
      dist_eq := fun s hs t ht ↦ by
        rw [hdab, mul_one]; simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, γ₂]
        rw [hce s hs, hce t ht]; refine max_eq_left (abs_le.mpr ⟨?_, ?_⟩)
        · rcases le_total s (1 - s) with h | h
          · rw [min_eq_left h]; linarith [min_le_left t (1 - t), neg_le_abs (s - t)]
          · rw [min_eq_right h]; linarith [min_le_right t (1 - t), le_abs_self (s - t)]
        · rcases le_total t (1 - t) with h | h
          · rw [min_eq_left h]; linarith [min_le_left s (1 - s), le_abs_self (s - t)]
          · rw [min_eq_right h]; linarith [min_le_right s (1 - s), neg_le_abs (s - t)] }
  refine le_antisymm hle (le_ripsConst_of_bigon hγ₂ hγ₁ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    fun s _ ↦ ?_)
  simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, γ₁, γ₂,
    hce (1 / 2) ⟨by norm_num, by norm_num⟩]
  exact le_max_of_le_right (by norm_num)

end Witnesses

end Metric
