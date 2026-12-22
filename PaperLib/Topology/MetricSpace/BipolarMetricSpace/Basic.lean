module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Bipolar Metric Spaces, Bisequences, and Completeness

This module develops the foundational theory of bipolar metric spaces $(E, P, \vartheta)$ in the
sense of Mutlu and Gürdal, bisequences, left/right/biconvergence, Cauchy bisequences, and
completeness:

1. **Bipolar metrics and elementary constructions**: `PaperLib.BipolarMetric.IsBipolarMetric`,
   central symmetry and the central triangle inequality on $E \cap P$, duality (`Function.swap`),
   positive scalar rescaling, subset restriction, metric-space instances, and the asymmetric
   witness `PaperLib.BipolarMetric.asymBipolarDist` on $((-\infty, 0], [0, \infty))$.
2. **Bisequences, convergence, Cauchy bisequences, and completeness**:
   `PaperLib.BipolarMetric.IsBiseq`, `PaperLib.BipolarMetric.LeftConvergesTo`,
   `PaperLib.BipolarMetric.RightConvergesTo`, `PaperLib.BipolarMetric.BiconvergesTo`,
   `PaperLib.BipolarMetric.IsCauchyBiseq`, `PaperLib.BipolarMetric.IsComplete`, diagonal vanishing
   along Cauchy bisequences, Cauchyness of biconvergent bisequences, central uniqueness of limits,
   joint convergence of Cauchy bisequences, metric-space and finite-carrier completeness bridges,
   completeness of `asymBipolarDist`, and incompleteness on $(0, 1]$.

## Main declarations

- `PaperLib.BipolarMetric.IsBipolarMetric`,
  `PaperLib.BipolarMetric.IsBipolarMetric.central_triangle`,
  `PaperLib.BipolarMetric.IsBipolarMetric.dual`, `PaperLib.BipolarMetric.IsBipolarMetric.smul`,
  `PaperLib.BipolarMetric.IsBipolarMetric.mono_sets`, `PaperLib.BipolarMetric.isBipolarMetric_dist`,
  `PaperLib.BipolarMetric.isBipolarMetric_univ_dist`, `PaperLib.BipolarMetric.asymBipolarDist`,
  `PaperLib.BipolarMetric.isBipolarMetric_asymBipolarDist`,
  `PaperLib.BipolarMetric.asymBipolarDist_not_symm`.
- `PaperLib.BipolarMetric.IsBiseq`, `PaperLib.BipolarMetric.LeftConvergesTo`,
  `PaperLib.BipolarMetric.RightConvergesTo`, `PaperLib.BipolarMetric.BiconvergesTo`,
  `PaperLib.BipolarMetric.IsCauchyBiseq`, `PaperLib.BipolarMetric.IsComplete`.
- `PaperLib.BipolarMetric.IsBipolarMetric.tendsto_diag_of_isCauchyBiseq`,
  `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_of_biconvergesTo`,
  `PaperLib.BipolarMetric.IsBipolarMetric.eq_of_leftConvergesTo_central`,
  `PaperLib.BipolarMetric.IsBipolarMetric.eq_of_rightConvergesTo_central`,
  `PaperLib.BipolarMetric.IsBipolarMetric.biconvergesTo_unique`,
  `PaperLib.BipolarMetric.IsBipolarMetric.biconvergesTo_of_isCauchyBiseq`.
- `PaperLib.BipolarMetric.leftConvergesTo_dist_iff`,
  `PaperLib.BipolarMetric.rightConvergesTo_dist_iff`,
  `PaperLib.BipolarMetric.IsComplete.of_isClosed_metricSpace`,
  `PaperLib.BipolarMetric.isComplete_univ_dist_iff`, `PaperLib.BipolarMetric.IsComplete.of_finite`,
  `PaperLib.BipolarMetric.isComplete_asymBipolarDist`,
  `PaperLib.BipolarMetric.not_isComplete_Ioc_zero_one`.

## References

* Gopinath Janardhanan, Gunaseelan Mani, Nancy Delaila John Kennedy, Yaé Ulrich Gaba, *On Fixed
  Point Theorems in Bipolar Metric Spaces Involving Polynomial-Type Contractions*,
  arXiv:2508.05566 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.BipolarMetric

/-! ### Core Bipolar Metric Definition and Elementary Properties -/

section Definition

variable {X : Type*}

/-- A function $\vartheta : X \times X \to \mathbb{R}$ is a *bipolar metric* on a pair of subsets
$(E, P)$ of $X$ if $E$ and $P$ are nonempty, $\vartheta(e, f) \ge 0$ and
$\vartheta(e, f) = 0 \iff e = f$ for all $e \in E$ and $f \in P$, $\vartheta(u, v) =
\vartheta(v, u)$ for all $u, v \in E \cap P$, and the quadrilateral inequality
$\vartheta(e, f) \le \vartheta(e, z) + \vartheta(r, z) + \vartheta(r, f)$ holds for all
$e, r \in E$ and $z, f \in P$. -/
@[expose]
def IsBipolarMetric (E P : Set X) (ϑ : X → X → ℝ) : Prop :=
  E.Nonempty ∧ P.Nonempty ∧
    (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ ϑ e f) ∧
    (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → (ϑ e f = 0 ↔ e = f)) ∧
    (∀ ⦃u⦄, u ∈ E ∩ P → ∀ ⦃v⦄, v ∈ E ∩ P → ϑ u v = ϑ v u) ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃r⦄, r ∈ E → ∀ ⦃z⦄, z ∈ P → ∀ ⦃f⦄, f ∈ P →
      ϑ e f ≤ ϑ e z + ϑ r z + ϑ r f

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsBipolarMetric`. -/
lemma isBipolarMetric_def (E P : Set X) (ϑ : X → X → ℝ) :
    IsBipolarMetric E P ϑ =
      (E.Nonempty ∧ P.Nonempty ∧
        (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ ϑ e f) ∧
        (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → (ϑ e f = 0 ↔ e = f)) ∧
        (∀ ⦃u⦄, u ∈ E ∩ P → ∀ ⦃v⦄, v ∈ E ∩ P → ϑ u v = ϑ v u) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃r⦄, r ∈ E → ∀ ⦃z⦄, z ∈ P → ∀ ⦃f⦄, f ∈ P →
          ϑ e f ≤ ϑ e z + ϑ r z + ϑ r f) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsBipolarMetric`. -/
@[grind =]
lemma isBipolarMetric_iff {E P : Set X} {ϑ : X → X → ℝ} :
    IsBipolarMetric E P ϑ ↔
      E.Nonempty ∧ P.Nonempty ∧
        (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ ϑ e f) ∧
        (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → (ϑ e f = 0 ↔ e = f)) ∧
        (∀ ⦃u⦄, u ∈ E ∩ P → ∀ ⦃v⦄, v ∈ E ∩ P → ϑ u v = ϑ v u) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃r⦄, r ∈ E → ∀ ⦃z⦄, z ∈ P → ∀ ⦃f⦄, f ∈ P →
          ϑ e f ≤ ϑ e z + ϑ r z + ϑ r f := Iff.rfl

/-- The left pole $E$ of a bipolar metric space $(E, P, \vartheta)$ is nonempty. -/
lemma IsBipolarMetric.left_nonempty {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) : E.Nonempty := hϑ.1

/-- The right pole $P$ of a bipolar metric space $(E, P, \vartheta)$ is nonempty. -/
lemma IsBipolarMetric.right_nonempty {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) : P.Nonempty := hϑ.2.1

/-- Every bipolar metric is nonnegative on $E \times P$. -/
lemma IsBipolarMetric.nonneg {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) : 0 ≤ ϑ e f :=
  hϑ.2.2.1 he hf

/-- On $E \times P$, a bipolar metric vanishes if and only if its arguments coincide. -/
lemma IsBipolarMetric.eq_zero_iff {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) : ϑ e f = 0 ↔ e = f :=
  hϑ.2.2.2.1 he hf

/-- Self-distance vanishes at any point lying in both $E$ and $P$. -/
lemma IsBipolarMetric.self_of_mem {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {u : X} (huE : u ∈ E) (huP : u ∈ P) : ϑ u u = 0 :=
  (hϑ.eq_zero_iff huE huP).mpr rfl

/-- Self-distance vanishes on the central intersection $E \cap P$. -/
lemma IsBipolarMetric.self_central {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {u : X} (hu : u ∈ E ∩ P) : ϑ u u = 0 :=
  hϑ.self_of_mem hu.1 hu.2

/-- Distinct points $e \in E$ and $f \in P$ have strictly positive bipolar distance. -/
lemma IsBipolarMetric.pos_of_ne {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) (hne : e ≠ f) : 0 < ϑ e f :=
  lt_of_le_of_ne (hϑ.nonneg he hf) (Ne.symm (mt (hϑ.eq_zero_iff he hf).mp hne))

/-- Symmetry of a bipolar metric on the central intersection $E \cap P$. -/
lemma IsBipolarMetric.central_symm {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {u v : X} (hu : u ∈ E ∩ P) (hv : v ∈ E ∩ P) : ϑ u v = ϑ v u :=
  hϑ.2.2.2.2.1 hu hv

/-- Quadrilateral inequality of a bipolar metric:
$\vartheta(e, f) \le \vartheta(e, z) + \vartheta(r, z) + \vartheta(r, f)$ for $e, r \in E$ and
$z, f \in P$. -/
lemma IsBipolarMetric.quad_ineq {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {e r z f : X} (he : e ∈ E) (hr : r ∈ E) (hz : z ∈ P) (hf : f ∈ P) :
    ϑ e f ≤ ϑ e z + ϑ r z + ϑ r f :=
  hϑ.2.2.2.2.2 he hr hz hf

/-- On the central intersection $E \cap P$, a bipolar metric satisfies the ordinary triangle
inequality $\vartheta(u, w) \le \vartheta(u, v) + \vartheta(v, w)$. -/
theorem IsBipolarMetric.central_triangle {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {u v w : X} (hu : u ∈ E ∩ P) (hv : v ∈ E ∩ P)
    (hw : w ∈ E ∩ P) : ϑ u w ≤ ϑ u v + ϑ v w := by
  simpa [hϑ.self_central hv] using hϑ.quad_ineq hu.1 hv.1 hv.2 hw.2

/-- Duality of bipolar metric spaces: swapping the poles $(E, P)$ and reversing the arguments of
$\vartheta$ yields a bipolar metric on $(P, E)$. -/
theorem IsBipolarMetric.dual {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ) :
    IsBipolarMetric P E (Function.swap ϑ) := by
  refine ⟨hϑ.right_nonempty, hϑ.left_nonempty, fun e he f hf ↦ hϑ.nonneg hf he,
    fun e he f hf ↦ (hϑ.eq_zero_iff hf he).trans eq_comm,
    fun u hu v hv ↦ hϑ.central_symm ⟨hv.2, hv.1⟩ ⟨hu.2, hu.1⟩,
    fun e he r hr z hz f hf ↦ ?_⟩
  have hq := hϑ.quad_ineq hf hz hr he
  dsimp only [Function.swap]
  linarith

/-- Swapping arguments and poles preserves `PaperLib.BipolarMetric.IsBipolarMetric`. -/
@[simp]
theorem isBipolarMetric_swap_iff {E P : Set X} {ϑ : X → X → ℝ} :
    IsBipolarMetric P E (Function.swap ϑ) ↔ IsBipolarMetric E P ϑ :=
  ⟨fun hϑ ↦ hϑ.dual, fun hϑ ↦ hϑ.dual⟩

/-- Scaling a bipolar metric by a strictly positive real constant $c > 0$ preserves the bipolar
metric axioms. -/
theorem IsBipolarMetric.smul {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {c : ℝ} (hc : 0 < c) : IsBipolarMetric E P (fun x y ↦ c * ϑ x y) := by
  refine ⟨hϑ.left_nonempty, hϑ.right_nonempty,
    fun e he f hf ↦ mul_nonneg hc.le (hϑ.nonneg he hf),
    fun e he f hf ↦ by simp [hc.ne', hϑ.eq_zero_iff he hf],
    fun u hu v hv ↦ by simp [hϑ.central_symm hu hv],
    fun e he r hr z hz f hf ↦ ?_⟩
  calc
    c * ϑ e f ≤ c * (ϑ e z + ϑ r z + ϑ r f) :=
      mul_le_mul_of_nonneg_left (hϑ.quad_ineq he hr hz hf) hc.le
    _ = c * ϑ e z + c * ϑ r z + c * ϑ r f := by ring

/-- Restricting a bipolar metric $(E, P, \vartheta)$ to nonempty subsets $E' \subseteq E$ and
$P' \subseteq P$ yields a bipolar metric $(E', P', \vartheta)$. -/
theorem IsBipolarMetric.mono_sets {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    {E' P' : Set X} (hE' : E'.Nonempty) (hP' : P'.Nonempty) (hEE : E' ⊆ E) (hPP : P' ⊆ P) :
    IsBipolarMetric E' P' ϑ :=
  ⟨hE', hP', fun _ he _ hf ↦ hϑ.nonneg (hEE he) (hPP hf),
    fun _ he _ hf ↦ hϑ.eq_zero_iff (hEE he) (hPP hf),
    fun _ hu _ hv ↦ hϑ.central_symm ⟨hEE hu.1, hPP hu.2⟩ ⟨hEE hv.1, hPP hv.2⟩,
    fun _ he _ hr _ hz _ hf ↦ hϑ.quad_ineq (hEE he) (hEE hr) (hPP hz) (hPP hf)⟩

/-- On any metric space $(X, \mathrm{dist})$, every pair of nonempty subsets $(E, P)$ forms a
bipolar metric space under $\mathrm{dist}$. -/
theorem isBipolarMetric_dist [MetricSpace X] {E P : Set X} (hE : E.Nonempty) (hP : P.Nonempty) :
    IsBipolarMetric E P (dist : X → X → ℝ) := by
  refine ⟨hE, hP, fun _ _ _ _ ↦ dist_nonneg, fun _ _ _ _ ↦ dist_eq_zero,
    fun _ _ _ _ ↦ dist_comm _ _, fun e _ r _ z _ f _ ↦ ?_⟩
  calc
    dist e f ≤ dist e z + dist z f := dist_triangle e z f
    _ ≤ dist e z + (dist z r + dist r f) := add_le_add_right (dist_triangle z r f) _
    _ = dist e z + dist r z + dist r f := by rw [dist_comm z r, add_assoc]

/-- Every nonempty metric space $(X, \mathrm{dist})$ is a bipolar metric space on
$(\mathrm{univ}, \mathrm{univ})$. -/
theorem isBipolarMetric_univ_dist [MetricSpace X] [Nonempty X] :
    IsBipolarMetric Set.univ Set.univ (dist : X → X → ℝ) :=
  isBipolarMetric_dist Set.univ_nonempty Set.univ_nonempty

/-- Whenever $E$ and $P$ admit a pair of distinct elements $e \in E$ and $f \in P$, the identically
zero function is not a bipolar metric on $(E, P)$. -/
theorem not_isBipolarMetric_const_zero {E P : Set X} (hne : ∃ e ∈ E, ∃ f ∈ P, e ≠ f) :
    ¬ IsBipolarMetric E P (fun _ _ ↦ (0 : ℝ)) := by
  intro hϑ
  rcases hne with ⟨e, he, f, hf, hne'⟩
  exact hne' ((hϑ.eq_zero_iff he hf).mp rfl)

end Definition

/-- The asymmetric function $\vartheta(x, y) = -x + 2 y$ on $\mathbb{R}$, which defines a genuine
asymmetric bipolar metric on $((-\infty, 0], [0, \infty))$. -/
@[expose]
def asymBipolarDist (x y : ℝ) : ℝ := -x + 2 * y

/-- Definitional unfolding of `PaperLib.BipolarMetric.asymBipolarDist`. -/
lemma asymBipolarDist_def (x y : ℝ) : asymBipolarDist x y = -x + 2 * y := rfl

/-- Pointwise evaluation of `PaperLib.BipolarMetric.asymBipolarDist`. -/
@[simp, grind =]
lemma asymBipolarDist_apply (x y : ℝ) : asymBipolarDist x y = -x + 2 * y := rfl

/-- The function $\vartheta(x, y) = -x + 2 y$ is a bipolar metric on the pair
$((-\infty, 0], [0, \infty))$ in $\mathbb{R}$. -/
theorem isBipolarMetric_asymBipolarDist :
    IsBipolarMetric (Set.Iic 0) (Set.Ici 0) asymBipolarDist := by
  refine ⟨⟨0, mem_Iic.mpr le_rfl⟩, ⟨0, mem_Ici.mpr le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro e he f hf
    have he' : e ≤ 0 := mem_Iic.mp he
    have hf' : 0 ≤ f := mem_Ici.mp hf
    simp only [asymBipolarDist_apply]
    linarith
  · intro e he f hf
    have he' : e ≤ 0 := mem_Iic.mp he
    have hf' : 0 ≤ f := mem_Ici.mp hf
    simp only [asymBipolarDist_apply]
    constructor <;> intro h <;> linarith
  · intro u hu v hv
    have hu1 : u ≤ 0 := mem_Iic.mp hu.1
    have hu2 : 0 ≤ u := mem_Ici.mp hu.2
    have hv1 : v ≤ 0 := mem_Iic.mp hv.1
    have hv2 : 0 ≤ v := mem_Ici.mp hv.2
    simp only [asymBipolarDist_apply]
    linarith
  · intro e he r hr z hz f hf
    have he' : e ≤ 0 := mem_Iic.mp he
    have hr' : r ≤ 0 := mem_Iic.mp hr
    have hz' : 0 ≤ z := mem_Ici.mp hz
    have hf' : 0 ≤ f := mem_Ici.mp hf
    simp only [asymBipolarDist_apply]
    linarith

/-- `PaperLib.BipolarMetric.asymBipolarDist` is not globally symmetric on $\mathbb{R}$:
$\vartheta(-1, 1) = 3 \ne -3 = \vartheta(1, -1)$. -/
theorem asymBipolarDist_not_symm : asymBipolarDist (-1) 1 ≠ asymBipolarDist 1 (-1) := by
  norm_num [asymBipolarDist_apply]

/-! ### Bisequences, Convergence, Cauchy Bisequences, and Completeness -/

section Bisequences

variable {X : Type*}

/-- A pair of sequences $(g, h)$ in $X$ is a *bisequence* on $(E, P)$ if $g_n \in E$ and
$h_n \in P$ for every $n \in \mathbb{N}$. -/
@[expose]
def IsBiseq (E P : Set X) (g h : ℕ → X) : Prop :=
  (∀ n, g n ∈ E) ∧ ∀ n, h n ∈ P

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsBiseq`. -/
lemma isBiseq_def (E P : Set X) (g h : ℕ → X) :
    IsBiseq E P g h = ((∀ n, g n ∈ E) ∧ ∀ n, h n ∈ P) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsBiseq`. -/
@[grind =]
lemma isBiseq_iff {E P : Set X} {g h : ℕ → X} :
    IsBiseq E P g h ↔ (∀ n, g n ∈ E) ∧ ∀ n, h n ∈ P := Iff.rfl

/-- Every left term $g_n$ of a bisequence on $(E, P)$ belongs to $E$. -/
lemma IsBiseq.left_mem {E P : Set X} {g h : ℕ → X} (hbi : IsBiseq E P g h) (n : ℕ) :
    g n ∈ E :=
  hbi.1 n

/-- Every right term $h_n$ of a bisequence on $(E, P)$ belongs to $P$. -/
lemma IsBiseq.right_mem {E P : Set X} {g h : ℕ → X} (hbi : IsBiseq E P g h) (n : ℕ) :
    h n ∈ P :=
  hbi.2 n

/-- Swapping $(g, h)$ turns a bisequence on $(E, P)$ into a bisequence on $(P, E)$. -/
lemma IsBiseq.dual {E P : Set X} {g h : ℕ → X} (hbi : IsBiseq E P g h) : IsBiseq P E h g :=
  ⟨hbi.2, hbi.1⟩

/-- Shifting both components of a bisequence preserves `PaperLib.BipolarMetric.IsBiseq`. -/
lemma IsBiseq.shift {E P : Set X} {g h : ℕ → X} (hbi : IsBiseq E P g h) (k : ℕ) :
    IsBiseq E P (fun n ↦ g (n + k)) (fun m ↦ h (m + k)) :=
  ⟨fun n ↦ hbi.1 (n + k), fun m ↦ hbi.2 (m + k)⟩

/-- A sequence $g : \mathbb{N} \to X$ *left-converges* to $v \in X$ with respect to $\vartheta$ if
$\lim_{n \to \infty} \vartheta(g_n, v) = 0$. -/
@[expose]
def LeftConvergesTo (ϑ : X → X → ℝ) (g : ℕ → X) (v : X) : Prop :=
  Tendsto (fun n ↦ ϑ (g n) v) atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.BipolarMetric.LeftConvergesTo`. -/
lemma leftConvergesTo_def (ϑ : X → X → ℝ) (g : ℕ → X) (v : X) :
    LeftConvergesTo ϑ g v = Tendsto (fun n ↦ ϑ (g n) v) atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.LeftConvergesTo`. -/
@[grind =]
lemma leftConvergesTo_iff {ϑ : X → X → ℝ} {g : ℕ → X} {v : X} :
    LeftConvergesTo ϑ g v ↔ Tendsto (fun n ↦ ϑ (g n) v) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of left convergence for a sequence $g$ in $E$ and a target
point $v \in P$ in a bipolar metric space $(E, P, \vartheta)$. -/
theorem IsBipolarMetric.leftConvergesTo_iff_eps {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g : ℕ → X} {v : X} (hg : ∀ n, g n ∈ E) (hv : v ∈ P) :
    LeftConvergesTo ϑ g v ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ϑ (g n) v < ε := by
  rw [leftConvergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hϑ.nonneg (hg n) hv)] at hdist
    exact hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hϑ.nonneg (hg n) hv)]
    exact hN n hn

/-- Shifting a sequence by $k$ steps preserves `PaperLib.BipolarMetric.LeftConvergesTo`. -/
theorem LeftConvergesTo.shift {ϑ : X → X → ℝ} {g : ℕ → X} {v : X}
    (hg : LeftConvergesTo ϑ g v) (k : ℕ) : LeftConvergesTo ϑ (fun n ↦ g (n + k)) v :=
  hg.comp (tendsto_add_atTop_nat k)

/-- Passing to a subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$
preserves `PaperLib.BipolarMetric.LeftConvergesTo`. -/
theorem LeftConvergesTo.subseq {ϑ : X → X → ℝ} {g : ℕ → X} {v : X}
    (hg : LeftConvergesTo ϑ g v) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LeftConvergesTo ϑ (g ∘ φ) v :=
  hg.comp hφ

/-- A sequence $h : \mathbb{N} \to X$ *right-converges* to $u \in X$ with respect to $\vartheta$ if
$\lim_{n \to \infty} \vartheta(u, h_n) = 0$. -/
@[expose]
def RightConvergesTo (ϑ : X → X → ℝ) (h : ℕ → X) (u : X) : Prop :=
  Tendsto (fun n ↦ ϑ u (h n)) atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.BipolarMetric.RightConvergesTo`. -/
lemma rightConvergesTo_def (ϑ : X → X → ℝ) (h : ℕ → X) (u : X) :
    RightConvergesTo ϑ h u = Tendsto (fun n ↦ ϑ u (h n)) atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.RightConvergesTo`. -/
@[grind =]
lemma rightConvergesTo_iff {ϑ : X → X → ℝ} {h : ℕ → X} {u : X} :
    RightConvergesTo ϑ h u ↔ Tendsto (fun n ↦ ϑ u (h n)) atTop (nhds 0) := Iff.rfl

/-- Left convergence under `Function.swap ϑ` coincides with right convergence under `ϑ`. -/
@[simp]
lemma leftConvergesTo_swap_iff {ϑ : X → X → ℝ} {h : ℕ → X} {u : X} :
    LeftConvergesTo (Function.swap ϑ) h u ↔ RightConvergesTo ϑ h u := Iff.rfl

/-- Right convergence under `Function.swap ϑ` coincides with left convergence under `ϑ`. -/
@[simp]
lemma rightConvergesTo_swap_iff {ϑ : X → X → ℝ} {g : ℕ → X} {v : X} :
    RightConvergesTo (Function.swap ϑ) g v ↔ LeftConvergesTo ϑ g v := Iff.rfl

/-- $\varepsilon$-$N$ characterization of right convergence for a sequence $h$ in $P$ and a target
point $u \in E$ in a bipolar metric space $(E, P, \vartheta)$. -/
theorem IsBipolarMetric.rightConvergesTo_iff_eps {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {h : ℕ → X} {u : X} (hh : ∀ n, h n ∈ P) (hu : u ∈ E) :
    RightConvergesTo ϑ h u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ϑ u (h n) < ε :=
  hϑ.dual.leftConvergesTo_iff_eps hh hu

/-- Shifting a sequence by $k$ steps preserves `PaperLib.BipolarMetric.RightConvergesTo`. -/
theorem RightConvergesTo.shift {ϑ : X → X → ℝ} {h : ℕ → X} {u : X}
    (hh : RightConvergesTo ϑ h u) (k : ℕ) : RightConvergesTo ϑ (fun n ↦ h (n + k)) u :=
  hh.comp (tendsto_add_atTop_nat k)

/-- Passing to a subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$
preserves `PaperLib.BipolarMetric.RightConvergesTo`. -/
theorem RightConvergesTo.subseq {ϑ : X → X → ℝ} {h : ℕ → X} {u : X}
    (hh : RightConvergesTo ϑ h u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    RightConvergesTo ϑ (h ∘ φ) u :=
  hh.comp hφ

/-- A bisequence $(g, h)$ *biconverges* to $u$ in $(E, P, \vartheta)$ if $u \in E \cap P$, $g$
left-converges to $u$, and $h$ right-converges to $u$. -/
@[expose]
def BiconvergesTo (E P : Set X) (ϑ : X → X → ℝ) (g h : ℕ → X) (u : X) : Prop :=
  u ∈ E ∩ P ∧ LeftConvergesTo ϑ g u ∧ RightConvergesTo ϑ h u

/-- Definitional unfolding of `PaperLib.BipolarMetric.BiconvergesTo`. -/
lemma biconvergesTo_def (E P : Set X) (ϑ : X → X → ℝ) (g h : ℕ → X) (u : X) :
    BiconvergesTo E P ϑ g h u =
      (u ∈ E ∩ P ∧ LeftConvergesTo ϑ g u ∧ RightConvergesTo ϑ h u) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.BiconvergesTo`. -/
@[grind =]
lemma biconvergesTo_iff {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X} :
    BiconvergesTo E P ϑ g h u ↔
      u ∈ E ∩ P ∧ LeftConvergesTo ϑ g u ∧ RightConvergesTo ϑ h u := Iff.rfl

/-- The limit of a biconvergent bisequence lies in $E \cap P$. -/
lemma BiconvergesTo.mem_inter {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X}
    (hconv : BiconvergesTo E P ϑ g h u) : u ∈ E ∩ P :=
  hconv.1

/-- Left convergence extracted from `PaperLib.BipolarMetric.BiconvergesTo`. -/
lemma BiconvergesTo.leftConvergesTo {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X}
    (hconv : BiconvergesTo E P ϑ g h u) : LeftConvergesTo ϑ g u :=
  hconv.2.1

/-- Right convergence extracted from `PaperLib.BipolarMetric.BiconvergesTo`. -/
lemma BiconvergesTo.rightConvergesTo {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X}
    (hconv : BiconvergesTo E P ϑ g h u) : RightConvergesTo ϑ h u :=
  hconv.2.2

/-- Duality of biconvergence under swapping $(E, P)$, $(g, h)$, and $\vartheta$. -/
theorem BiconvergesTo.dual {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X}
    (hconv : BiconvergesTo E P ϑ g h u) : BiconvergesTo P E (Function.swap ϑ) h g u :=
  ⟨⟨hconv.1.2, hconv.1.1⟩, hconv.2.2, hconv.2.1⟩

/-- Biconvergence under `Function.swap ϑ` with swapped poles and sequences is equivalent to
biconvergence under `ϑ`. -/
@[simp]
theorem biconvergesTo_swap_iff {E P : Set X} {ϑ : X → X → ℝ} {g h : ℕ → X} {u : X} :
    BiconvergesTo P E (Function.swap ϑ) h g u ↔ BiconvergesTo E P ϑ g h u :=
  ⟨fun hconv ↦ hconv.dual, fun hconv ↦ hconv.dual⟩

/-- A pair of sequences $(g, h)$ is a *Cauchy bisequence* with respect to $\vartheta$ if
$\vartheta(g_n, h_m) \to 0$ jointly as $n, m \to \infty$, i.e., for every $\varepsilon > 0$ there
exists $N \in \mathbb{N}$ such that $\vartheta(g_n, h_m) < \varepsilon$ for all $n, m \ge N$. -/
@[expose]
def IsCauchyBiseq (ϑ : X → X → ℝ) (g h : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ϑ (g n) (h m) < ε

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsCauchyBiseq`. -/
lemma isCauchyBiseq_def (ϑ : X → X → ℝ) (g h : ℕ → X) :
    IsCauchyBiseq ϑ g h = (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ϑ (g n) (h m) < ε) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsCauchyBiseq`. -/
@[grind =]
lemma isCauchyBiseq_iff {ϑ : X → X → ℝ} {g h : ℕ → X} :
    IsCauchyBiseq ϑ g h ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ϑ (g n) (h m) < ε := Iff.rfl

/-- Duality of Cauchy bisequences under `Function.swap ϑ`. -/
theorem IsCauchyBiseq.dual {ϑ : X → X → ℝ} {g h : ℕ → X} (hc : IsCauchyBiseq ϑ g h) :
    IsCauchyBiseq (Function.swap ϑ) h g := by
  intro ε hε
  rcases hc ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm n hn ↦ hN n hn m hm⟩

/-- Cauchyness of $(h, g)$ under `Function.swap ϑ` is equivalent to Cauchyness of $(g, h)$ under
`ϑ`. -/
@[simp]
theorem isCauchyBiseq_swap_iff {ϑ : X → X → ℝ} {g h : ℕ → X} :
    IsCauchyBiseq (Function.swap ϑ) h g ↔ IsCauchyBiseq ϑ g h :=
  ⟨fun hc ↦ hc.dual, fun hc ↦ hc.dual⟩

/-- Shifting the left component of a Cauchy bisequence preserves
`PaperLib.BipolarMetric.IsCauchyBiseq`. -/
theorem IsCauchyBiseq.shift_left {ϑ : X → X → ℝ} {g h : ℕ → X}
    (hc : IsCauchyBiseq ϑ g h) (k : ℕ) : IsCauchyBiseq ϑ (fun n ↦ g (n + k)) h := by
  intro ε hε
  rcases hc ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn m hm ↦ hN (n + k) (Nat.le_add_right_of_le hn) m hm⟩

/-- Shifting the right component of a Cauchy bisequence preserves
`PaperLib.BipolarMetric.IsCauchyBiseq`. -/
theorem IsCauchyBiseq.shift_right {ϑ : X → X → ℝ} {g h : ℕ → X}
    (hc : IsCauchyBiseq ϑ g h) (k : ℕ) : IsCauchyBiseq ϑ g (fun m ↦ h (m + k)) := by
  intro ε hε
  rcases hc ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn m hm ↦ hN n hn (m + k) (Nat.le_add_right_of_le hm)⟩

/-- Shifting both components of a Cauchy bisequence by $k$ steps preserves
`PaperLib.BipolarMetric.IsCauchyBiseq`. -/
theorem IsCauchyBiseq.shift {ϑ : X → X → ℝ} {g h : ℕ → X}
    (hc : IsCauchyBiseq ϑ g h) (k : ℕ) :
    IsCauchyBiseq ϑ (fun n ↦ g (n + k)) (fun m ↦ h (m + k)) :=
  (hc.shift_left k).shift_right k

/-- A bipolar metric space $(E, P, \vartheta)$ is *complete* if every Cauchy bisequence on $(E, P)$
biconverges to some central point $u \in E \cap P$. -/
@[expose]
def IsComplete (E P : Set X) (ϑ : X → X → ℝ) : Prop :=
  ∀ g h : ℕ → X, IsBiseq E P g h → IsCauchyBiseq ϑ g h → ∃ u, BiconvergesTo E P ϑ g h u

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsComplete`. -/
lemma isComplete_def (E P : Set X) (ϑ : X → X → ℝ) :
    IsComplete E P ϑ =
      (∀ g h : ℕ → X, IsBiseq E P g h → IsCauchyBiseq ϑ g h →
        ∃ u, BiconvergesTo E P ϑ g h u) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {E P : Set X} {ϑ : X → X → ℝ} :
    IsComplete E P ϑ ↔
      ∀ g h : ℕ → X, IsBiseq E P g h → IsCauchyBiseq ϑ g h →
        ∃ u, BiconvergesTo E P ϑ g h u := Iff.rfl

/-- Completeness is preserved under bipolar duality (`Function.swap ϑ`). -/
theorem IsComplete.dual {E P : Set X} {ϑ : X → X → ℝ} (hc : IsComplete E P ϑ) :
    IsComplete P E (Function.swap ϑ) := by
  intro h g hbi hcauchy
  rcases hc g h hbi.dual hcauchy.dual with ⟨u, hu⟩
  exact ⟨u, hu.dual⟩

/-- Completeness of $(P, E, \mathrm{swap}\,\vartheta)$ is equivalent to completeness of
$(E, P, \vartheta)$. -/
@[simp]
theorem isComplete_swap_iff {E P : Set X} {ϑ : X → X → ℝ} :
    IsComplete P E (Function.swap ϑ) ↔ IsComplete E P ϑ :=
  ⟨fun hc ↦ hc.dual, fun hc ↦ hc.dual⟩

/-! ### Fundamental Convergence and Uniqueness Theorems -/

/-- Along any Cauchy bisequence $(g, h)$ on $(E, P)$ in a bipolar metric space, the diagonal
distances $\vartheta(g_n, h_n)$ converge to $0$. -/
theorem IsBipolarMetric.tendsto_diag_of_isCauchyBiseq {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    (hc : IsCauchyBiseq ϑ g h) :
    Tendsto (fun n ↦ ϑ (g n) (h n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hc ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hϑ.nonneg (hbi.left_mem n) (hbi.right_mem n))]
  exact hN n hn n hn

/-- Every biconvergent bisequence in a bipolar metric space $(E, P, \vartheta)$ is a Cauchy
bisequence. -/
theorem IsBipolarMetric.isCauchyBiseq_of_biconvergesTo {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} {u : X} (hbi : IsBiseq E P g h)
    (hconv : BiconvergesTo E P ϑ g h u) : IsCauchyBiseq ϑ g h := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  rcases (hϑ.leftConvergesTo_iff_eps hbi.1 hconv.1.2).mp hconv.2.1 (ε / 2) hhalf with ⟨N₁, hN₁⟩
  rcases (hϑ.rightConvergesTo_iff_eps hbi.2 hconv.1.1).mp hconv.2.2 (ε / 2) hhalf with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
  have hq := hϑ.quad_ineq (hbi.1 n) hconv.1.1 hconv.1.2 (hbi.2 m)
  have huu : ϑ u u = 0 := hϑ.self_central hconv.1
  have hgn : ϑ (g n) u < ε / 2 := hN₁ n ((le_max_left _ _).trans hn)
  have hhm : ϑ u (h m) < ε / 2 := hN₂ m ((le_max_right _ _).trans hm)
  linarith

/-- Central uniqueness of left limits: if a sequence $g$ in $E$ left-converges both to a central
point $u \in E \cap P$ and to a point $v \in P$, then $u = v$. -/
theorem IsBipolarMetric.eq_of_leftConvergesTo_central {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g : ℕ → X} {u v : X} (hg : ∀ n, g n ∈ E)
    (hu : u ∈ E ∩ P) (hv : v ∈ P) (hgu : LeftConvergesTo ϑ g u)
    (hgv : LeftConvergesTo ϑ g v) : u = v := by
  have hsum : Tendsto (fun n ↦ ϑ (g n) u + ϑ (g n) v) atTop (nhds 0) := by
    simpa using hgu.add hgv
  have hle : ϑ u v ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun n ↦ by
      simpa [hϑ.self_central hu] using hϑ.quad_ineq hu.1 (hg n) hu.2 hv
  exact (hϑ.eq_zero_iff hu.1 hv).mp (le_antisymm hle (hϑ.nonneg hu.1 hv))

/-- Central uniqueness of right limits: if a sequence $h$ in $P$ right-converges both to a central
point $u \in E \cap P$ and to a point $v \in E$, then $u = v$. -/
theorem IsBipolarMetric.eq_of_rightConvergesTo_central {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {h : ℕ → X} {u v : X} (hh : ∀ n, h n ∈ P)
    (hu : u ∈ E ∩ P) (hv : v ∈ E) (hhu : RightConvergesTo ϑ h u)
    (hhv : RightConvergesTo ϑ h v) : u = v :=
  hϑ.dual.eq_of_leftConvergesTo_central hh ⟨hu.2, hu.1⟩ hv hhu hhv

/-- Limits of biconvergent bisequences in a bipolar metric space are unique. -/
theorem IsBipolarMetric.biconvergesTo_unique {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} {u v : X} (hbi : IsBiseq E P g h)
    (hu : BiconvergesTo E P ϑ g h u) (hv : BiconvergesTo E P ϑ g h v) : u = v :=
  hϑ.eq_of_leftConvergesTo_central hbi.1 hu.1 hv.1.2 hu.2.1 hv.2.1

/-- If $(g, h)$ is a Cauchy bisequence on $(E, P)$ such that $g$ left-converges to $v \in P$ and
$h$ right-converges to $u \in E$, then $u = v$ and $(g, h)$ biconverges to $u \in E \cap P$. -/
theorem IsBipolarMetric.biconvergesTo_of_isCauchyBiseq {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} {u v : X} (hbi : IsBiseq E P g h)
    (hc : IsCauchyBiseq ϑ g h) (hv : v ∈ P) (hu : u ∈ E) (hg : LeftConvergesTo ϑ g v)
    (hh : RightConvergesTo ϑ h u) : u = v ∧ BiconvergesTo E P ϑ g h u := by
  have hdiag := hϑ.tendsto_diag_of_isCauchyBiseq hbi hc
  have hsum : Tendsto (fun n ↦ ϑ u (h n) + ϑ (g n) (h n) + ϑ (g n) v) atTop (nhds 0) := by
    simpa using (hh.add hdiag).add hg
  have hle : ϑ u v ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun n ↦
      hϑ.quad_ineq hu (hbi.1 n) (hbi.2 n) hv
  have huv : u = v := (hϑ.eq_zero_iff hu hv).mp (le_antisymm hle (hϑ.nonneg hu hv))
  refine ⟨huv, ⟨hu, huv ▸ hv⟩, huv ▸ hg, hh⟩

/-- If $(g, h)$ is a Cauchy bisequence on $(E, P)$ and $g$ left-converges to a central point
$u \in E \cap P$, then $(g, h)$ biconverges to $u$. -/
theorem IsBipolarMetric.biconvergesTo_of_leftConvergesTo_of_isCauchyBiseq
    {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} {u : X}
    (hbi : IsBiseq E P g h) (hc : IsCauchyBiseq ϑ g h) (hu : u ∈ E ∩ P)
    (hg : LeftConvergesTo ϑ g u) : BiconvergesTo E P ϑ g h u := by
  refine ⟨hu, hg, ?_⟩
  have hdiag := hϑ.tendsto_diag_of_isCauchyBiseq hbi hc
  have hsum : Tendsto (fun n ↦ ϑ (g n) u + ϑ (g n) (h n)) atTop (nhds 0) := by
    simpa using hg.add hdiag
  exact squeeze_zero (fun n ↦ hϑ.nonneg hu.1 (hbi.2 n))
    (fun n ↦ by simpa [hϑ.self_central hu] using hϑ.quad_ineq hu.1 (hbi.1 n) hu.2 (hbi.2 n)) hsum

/-- If $(g, h)$ is a Cauchy bisequence on $(E, P)$ and $h$ right-converges to a central point
$u \in E \cap P$, then $(g, h)$ biconverges to $u$. -/
theorem IsBipolarMetric.biconvergesTo_of_rightConvergesTo_of_isCauchyBiseq
    {E P : Set X} {ϑ : X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} {u : X}
    (hbi : IsBiseq E P g h) (hc : IsCauchyBiseq ϑ g h) (hu : u ∈ E ∩ P)
    (hh : RightConvergesTo ϑ h u) : BiconvergesTo E P ϑ g h u :=
  (hϑ.dual.biconvergesTo_of_leftConvergesTo_of_isCauchyBiseq hbi.dual hc.dual
    ⟨hu.2, hu.1⟩ hh).dual

/-! ### Metric-Space and Completeness Bridges -/

/-- On a metric space, left convergence under `dist` agrees with standard topological convergence
`Tendsto g atTop (nhds v)`. -/
theorem leftConvergesTo_dist_iff [MetricSpace X] {g : ℕ → X} {v : X} :
    LeftConvergesTo (dist : X → X → ℝ) g v ↔ Tendsto g atTop (nhds v) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- On a metric space, right convergence under `dist` agrees with standard topological convergence
`Tendsto h atTop (nhds u)`. -/
theorem rightConvergesTo_dist_iff [MetricSpace X] {h : ℕ → X} {u : X} :
    RightConvergesTo (dist : X → X → ℝ) h u ↔ Tendsto h atTop (nhds u) := by
  rw [rightConvergesTo_iff]
  simp_rw [dist_comm u]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- In a complete metric space $(X, \mathrm{dist})$, every pair of closed subsets $(E, P)$ forms a
complete bipolar metric space. -/
theorem IsComplete.of_isClosed_metricSpace [MetricSpace X] [CompleteSpace X] {E P : Set X}
    (hE : IsClosed E) (hP : IsClosed P) : IsComplete E P (dist : X → X → ℝ) := by
  intro g h hbi hc
  have hcauchy_g : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hc (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : dist (g m) (h N) < ε / 2 := hN m hm N le_rfl
    have hn' : dist (g n) (h N) < ε / 2 := hN n hn N le_rfl
    calc
      dist (g m) (g n) ≤ dist (g m) (h N) + dist (h N) (g n) := dist_triangle _ _ _
      _ = dist (g m) (h N) + dist (g n) (h N) := by rw [dist_comm (h N) (g n)]
      _ < ε / 2 + ε / 2 := add_lt_add hm' hn'
      _ = ε := add_halves ε
  rcases cauchySeq_tendsto_of_complete hcauchy_g with ⟨u, hg_lim⟩
  have hh_lim : Tendsto h atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    rcases hc (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
    let N := max N₁ N₂
    refine ⟨N, fun m hm ↦ ?_⟩
    have hgN : dist (g N) u < ε / 2 := hN₁ N (le_max_left _ _)
    have hgh : dist (g N) (h m) < ε / 2 := hN₂ N (le_max_right _ _) m ((le_max_right _ _).trans hm)
    calc
      dist (h m) u ≤ dist (h m) (g N) + dist (g N) u := dist_triangle _ _ _
      _ = dist (g N) (h m) + dist (g N) u := by rw [dist_comm (h m) (g N)]
      _ < ε / 2 + ε / 2 := add_lt_add hgh hgN
      _ = ε := add_halves ε
  have huE : u ∈ E := hE.mem_of_tendsto hg_lim (Eventually.of_forall hbi.1)
  have huP : u ∈ P := hP.mem_of_tendsto hh_lim (Eventually.of_forall hbi.2)
  exact ⟨u, ⟨huE, huP⟩, leftConvergesTo_dist_iff.mpr hg_lim, rightConvergesTo_dist_iff.mpr hh_lim⟩

/-- On a metric space $(X, \mathrm{dist})$, bipolar completeness on $(\mathrm{univ}, \mathrm{univ})$
is equivalent to standard metric completeness `CompleteSpace X`. -/
theorem isComplete_univ_dist_iff [MetricSpace X] :
    IsComplete Set.univ Set.univ (dist : X → X → ℝ) ↔ CompleteSpace X := by
  refine ⟨fun hcomp ↦ ?_, fun _ ↦ IsComplete.of_isClosed_metricSpace isClosed_univ isClosed_univ⟩
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  rcases hcomp x x ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩ (Metric.cauchySeq_iff.mp hx) with
    ⟨u, hu⟩
  exact ⟨u, leftConvergesTo_dist_iff.mp hu.2.1⟩

/-- Helper for `IsComplete.of_finite`: any left-infinite value $u$ of $g$ and right-infinite value
$v$ of $h$ along a Cauchy bisequence $(g, h)$ in a bipolar metric space must coincide. -/
private lemma eq_of_infinite_fibers_of_isCauchyBiseq {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    (hc : IsCauchyBiseq ϑ g h) {u v : X} (hgu : (g ⁻¹' {u}).Infinite)
    (hhv : (h ⁻¹' {v}).Infinite) : u = v := by
  rcases hgu.nonempty with ⟨n₀, hn₀⟩
  rcases hhv.nonempty with ⟨m₀, hm₀⟩
  have huE : u ∈ E := mem_preimage.mp hn₀ ▸ hbi.1 n₀
  have hvP : v ∈ P := mem_preimage.mp hm₀ ▸ hbi.2 m₀
  by_contra hne
  rcases hc (ϑ u v) (hϑ.pos_of_ne huE hvP hne) with ⟨N, hN⟩
  rcases hgu.exists_gt N with ⟨n, hn_eq, hn_gt⟩
  rcases hhv.exists_gt N with ⟨m, hm_eq, hm_gt⟩
  have hlt := hN n hn_gt.le m hm_gt.le
  rw [mem_preimage.mp hn_eq, mem_preimage.mp hm_eq] at hlt
  exact lt_irrefl _ hlt

/-- Helper for `IsComplete.of_finite`: on a finite carrier $X$, if $(h ⁻¹' \{v\})$ is infinite for a
Cauchy bisequence $(g, h)$, then $g_n = v$ eventually. -/
private lemma eventually_eq_of_finite_of_isCauchyBiseq [Finite X] {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    (hc : IsCauchyBiseq ϑ g h) {v : X} (hhv : (h ⁻¹' {v}).Infinite) :
    ∀ᶠ n in atTop, g n = v := by
  by_contra hnot
  have hinf : {n : ℕ | g n ≠ v}.Infinite := by
    refine infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ hnot (eventually_atTop.mpr ⟨B + 1, fun n hn ↦ ?_⟩)
    by_contra hnev
    exact absurd (hB hnev) (by omega)
  have hsub_inf : Infinite {n : ℕ // g n ≠ v} := hinf.to_subtype
  rcases Finite.exists_infinite_fiber (fun s : {n : ℕ // g n ≠ v} ↦ g s.val) with ⟨u', hu'_inf⟩
  have hu'_set : ((fun s : {n : ℕ // g n ≠ v} ↦ g s.val) ⁻¹' {u'}).Infinite :=
    Set.infinite_coe_iff.mp hu'_inf
  rcases hu'_set.nonempty with ⟨⟨n₁, hn₁_ne⟩, hn₁_eq⟩
  have hu'_ne : u' ≠ v := by
    have hgn₁ : g n₁ = u' := hn₁_eq
    exact hgn₁ ▸ hn₁_ne
  have hgu'_inf : (g ⁻¹' {u'}).Infinite := by
    refine (hu'_set.image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  exact hu'_ne (eq_of_infinite_fibers_of_isCauchyBiseq hϑ hbi hc hgu'_inf hhv)

/-- Every bipolar metric space $(E, P, \vartheta)$ on a finite carrier $X$ is complete. -/
theorem IsComplete.of_finite [Finite X] {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) : IsComplete E P ϑ := by
  intro g h hbi hc
  rcases Finite.exists_infinite_fiber g with ⟨u, hu_inf⟩
  rcases Finite.exists_infinite_fiber h with ⟨v, hv_inf⟩
  have hgu_inf : (g ⁻¹' {u}).Infinite := Set.infinite_coe_iff.mp hu_inf
  have hhv_inf : (h ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv_inf
  have huv : u = v := eq_of_infinite_fibers_of_isCauchyBiseq hϑ hbi hc hgu_inf hhv_inf
  rcases hgu_inf.nonempty with ⟨n₀, hn₀⟩
  rcases hhv_inf.nonempty with ⟨m₀, hm₀⟩
  have huE : u ∈ E := mem_preimage.mp hn₀ ▸ hbi.1 n₀
  have huP : u ∈ P := huv ▸ (mem_preimage.mp hm₀ ▸ hbi.2 m₀)
  have hu_mem : u ∈ E ∩ P := ⟨huE, huP⟩
  have hg_ev : ∀ᶠ n in atTop, g n = u :=
    huv ▸ eventually_eq_of_finite_of_isCauchyBiseq hϑ hbi hc hhv_inf
  have hh_ev : ∀ᶠ m in atTop, h m = u :=
    eventually_eq_of_finite_of_isCauchyBiseq hϑ.dual hbi.dual hc.dual hgu_inf
  have huu : ϑ u u = 0 := hϑ.self_central hu_mem
  have hg_conv : LeftConvergesTo ϑ g u :=
    tendsto_const_nhds.congr' (hg_ev.mono fun n hn ↦ by simp [hn, huu])
  have hh_conv : RightConvergesTo ϑ h u :=
    tendsto_const_nhds.congr' (hh_ev.mono fun m hm ↦ by simp [hm, huu])
  exact ⟨u, hu_mem, hg_conv, hh_conv⟩

end Bisequences

/-- The asymmetric bipolar metric space $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$ on
$\mathbb{R}$ is complete, with every Cauchy bisequence biconverging to $0$. -/
theorem isComplete_asymBipolarDist :
    IsComplete (Set.Iic 0) (Set.Ici 0) asymBipolarDist := by
  intro g h hbi hc
  have h0_mem : (0 : ℝ) ∈ Set.Iic 0 ∩ Set.Ici 0 := ⟨mem_Iic.mpr le_rfl, mem_Ici.mpr le_rfl⟩
  refine ⟨0, h0_mem, ?_, ?_⟩
  · rw [isBipolarMetric_asymBipolarDist.leftConvergesTo_iff_eps hbi.1 h0_mem.2]
    intro ε hε
    rcases hc ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn N le_rfl
    have hhN : 0 ≤ h N := mem_Ici.mp (hbi.2 N)
    simp only [asymBipolarDist_apply] at hlt ⊢
    linarith
  · rw [isBipolarMetric_asymBipolarDist.rightConvergesTo_iff_eps hbi.2 h0_mem.1]
    intro ε hε
    rcases hc ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    have hlt := hN N le_rfl m hm
    have hgN : g N ≤ 0 := mem_Iic.mp (hbi.1 N)
    simp only [asymBipolarDist_apply] at hlt ⊢
    linarith

/-- The half-open interval $((0, 1], (0, 1])$ in $\mathbb{R}$ equipped with `dist` is not a complete
bipolar metric space, witnessed by $g_n = h_n = 1 / (n + 1)$. -/
theorem not_isComplete_Ioc_zero_one :
    ¬ IsComplete (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) dist := by
  intro hcomp
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hg_mem : ∀ n, g n ∈ Set.Ioc (0 : ℝ) 1 := by
    intro n
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hg0 : Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ < ε := by
        rw [div_lt_iff₀ hN_pos]
        have hmul := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (N : ℝ) + 1)
        linarith
  have hc : IsCauchyBiseq dist g g := Metric.cauchySeq_iff.mp hg0.cauchySeq
  rcases hcomp g g ⟨hg_mem, hg_mem⟩ hc with ⟨u, hu_mem, hu_left, _⟩
  have hu0 : u = 0 := tendsto_nhds_unique (leftConvergesTo_dist_iff.mp hu_left) hg0
  exact (mem_Ioc.mp hu_mem.1).1.ne' hu0

end PaperLib.BipolarMetric
