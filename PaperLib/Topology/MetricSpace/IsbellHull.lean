module

public import PaperLib.Topology.MetricSpace.AdmissibleHull

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Isbell Hyperconvex Hulls and Extremal Functions

For a pseudometric space $(X, d)$, a function $f : X \to \mathbb{R}$ is *extremal*
(`Metric.IsExtremal`) if $d(x, y) \le f(x) + f(y)$ for all $x, y \in X$ and $f(x)$ cannot be
strictly lowered while preserving this inequality: for every $x \in X$ and $\varepsilon > 0$,
there exists $y \in X$ with $f(x) - \varepsilon < d(x, y) - f(y)$. Equivalently, on any
nonempty space, $f(x) = \sup_{y \in X} (d(x, y) - f(y))$ with the right-hand side bounded above
(`Metric.isExtremal_iff_iSup`). Every extremal function is nonnegative and $1$-Lipschitz, and for
any two extremal functions $f, g$ and basepoint $x_0 \in X$, $|f(x) - g(x)| \le f(x_0) + g(x_0)$
uniformly on $X$.

The *Isbell hull* (`Metric.IsbellHull X`) of a metric space $X$ consists of all extremal functions
on $X$ equipped with the uniform supremum metric $d(f, g) = \sup_{x \in X} |f(x) - g(x)|$. The
Kuratowski-type map `Metric.isbellEmbedding` sending $x \in X$ to $y \mapsto d(x, y)$ is an
isometric embedding into `Metric.IsbellHull X` (`Metric.isometry_isbellEmbedding`). By Zorn's lemma,
`Metric.IsbellHull X` is hyperconvex (`Metric.isHyperconvex_isbellHull`); moreover, a metric space
is hyperconvex if and only if `Metric.isbellEmbedding` is surjective
(`Metric.isHyperconvex_iff_surjective_isbellEmbedding`), and every hyperconvex space is an
injective metric space admitting $K$-Lipschitz extensions from arbitrary subsets
(`Metric.IsHyperconvex.exists_lipschitzWith_extend`). When $X$ is compact, `Metric.IsbellHull X`
is compact by Arzel\`a--Ascoli (`Metric.compactSpace_isbellHull`), hence proper
(`Metric.properSpace_isbellHull`), and when $X$ is nontrivial its metric normal coefficient equals
$1/2$ (`Metric.metricNormalCoeff_isbellHull_of_nontrivial`).

## Main declarations

- `Metric.IsExtremal`, `Metric.isExtremal_def`, `Metric.isExtremal_iff`,
  `Metric.isExtremal_iff_iSup`: extremal functions on a pseudometric space and their guarded
  supremum characterization.
- `Metric.IsExtremal.nonneg`, `Metric.IsExtremal.dist_le_add`, `Metric.IsExtremal.sub_le_dist`,
  `Metric.IsExtremal.abs_sub_le_dist`, `Metric.IsExtremal.lipschitzWith_one`,
  `Metric.IsExtremal.continuous`, `Metric.IsExtremal.abs_sub_dist_le`,
  `Metric.IsExtremal.eq_dist_of_zero`, `Metric.IsExtremal.abs_sub_le_add`,
  `Metric.IsExtremal.bddAbove_abs_sub`, `Metric.IsExtremal.dist_self`,
  `Metric.IsExtremal.le_diam_univ`: nonnegativity, $1$-Lipschitzness, uniform pairwise bound,
  and extremality of distance functions.
- `Metric.IsbellHull`, `Metric.IsbellHull.instMetricSpace`, `Metric.IsbellHull.dist_def`,
  `Metric.IsbellHull.instBoundedSpace`, `Metric.diam_univ_isbellHull`,
  `Metric.isbellEmbedding`, `Metric.isometry_isbellEmbedding`,
  `Metric.dist_isbellEmbedding_eq`: Isbell hull carrier, supremum metric on general metric spaces,
  boundedness/diameter preservation, and canonical isometric embedding.
- `Metric.isHyperconvex_isbellHull`, `Metric.IsHyperconvex.surjective_isbellEmbedding`,
  `Metric.isHyperconvex_iff_surjective_isbellEmbedding`,
  `Metric.IsHyperconvex.isometryEquivIsbellHull`,
  `Metric.IsHyperconvex.exists_lipschitzWith_extend`,
  `Metric.IsHyperconvex.exists_lipschitzWith_retraction`,
  `Metric.exists_lipschitzWith_factor_isbellHull`: hyperconvexity of `Metric.IsbellHull X`,
  surjectivity equivalence, $K$-Lipschitz extension into hyperconvex spaces, and universal
  factorization.
- `Metric.compactSpace_isbellHull`, `Metric.properSpace_isbellHull`,
  `Metric.subsingleton_isbellHull_of_subsingleton`,
  `Metric.metricNormalCoeff_isbellHull_of_subsingleton`,
  `Metric.metricNormalCoeff_isbellHull_of_nontrivial`: compactness, properness, and normal
  structure coefficients of `Metric.IsbellHull X`.
- `Metric.isometryEquivIsbellHullBoolIcc`, `Metric.compactSpace_isbellHull_bool`,
  `Metric.properSpace_isbellHull_bool`, `Metric.isHyperconvex_isbellHull_bool`,
  `Metric.nontrivial_isbellHull_bool`, `Metric.metricNormalCoeff_isbellHull_bool_eq_half`,
  `Metric.not_isExtremal_const_one_bool`, `Metric.not_isExtremal_zero_real`: concrete witness
  identifying `IsbellHull Bool` (under `discreteBoolMetric`) isometrically with $[0, 1]$, and
  negative extremal benchmarks.

## References

* Rafael Espínola, Maria Japón, Daniel Souza, *Orbital Lipschitzian mappings and semigroup
  actions on metric spaces*, arXiv:2306.14303 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Metric

/-! ### Extremal Functions -/

section Extremal
variable {X : Type*} [PseudoMetricSpace X]

/-- A real-valued function `f : X → ℝ` on a pseudometric space is *extremal* if
`dist x y ≤ f x + f y` for all `x, y : X` and `f x` is the tightest possible value in the sense
that for every `x : X` and `ε > 0`, there exists `y : X` with `f x - ε < dist x y - f y`. -/
def IsExtremal (f : X → ℝ) : Prop :=
  (∀ x y : X, dist x y ≤ f x + f y) ∧
    ∀ x : X, ∀ ε > 0, ∃ y : X, f x - ε < dist x y - f y

/-- Definitional unfolding of `Metric.IsExtremal`. -/
theorem isExtremal_def (f : X → ℝ) :
    IsExtremal f =
      ((∀ x y : X, dist x y ≤ f x + f y) ∧
        ∀ x : X, ∀ ε > 0, ∃ y : X, f x - ε < dist x y - f y) := rfl

/-- Characterization of `Metric.IsExtremal`. -/
theorem isExtremal_iff {f : X → ℝ} :
    IsExtremal f ↔
      (∀ x y : X, dist x y ≤ f x + f y) ∧
        ∀ x : X, ∀ ε > 0, ∃ y : X, f x - ε < dist x y - f y := Iff.rfl

/-- On an empty space, every function `X → ℝ` is vacuously extremal. -/
@[simp] theorem isExtremal_empty [IsEmpty X] (f : X → ℝ) : IsExtremal f :=
  ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-- Guarded supremum characterization of `Metric.IsExtremal` on a nonempty pseudometric space.
The `BddAbove` conjunct prevents `Real.sSup` from defaulting to `0` on unbounded ranges. -/
theorem isExtremal_iff_iSup [Nonempty X] {f : X → ℝ} :
    IsExtremal f ↔
      (∀ x : X, BddAbove (Set.range fun y : X ↦ dist x y - f y)) ∧
        ∀ x : X, f x = ⨆ y : X, dist x y - f y := by
  refine ⟨fun ⟨hle, hlt⟩ ↦ ?_, fun ⟨hbdd, heq⟩ ↦ ?_⟩
  · have hbdd : ∀ x : X, BddAbove (Set.range fun y : X ↦ dist x y - f y) := fun x ↦
      ⟨f x, by rintro _ ⟨y, rfl⟩; linarith [hle x y]⟩
    refine ⟨hbdd, fun x ↦ le_antisymm ?_ (ciSup_le fun y ↦ by linarith [hle x y])⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy⟩ := hlt x ε hε
    have hle_sup : dist x y - f y ≤ ⨆ z : X, dist x z - f z := le_ciSup (hbdd x) y
    linarith
  · refine ⟨fun x y ↦ ?_, fun x ε hε ↦ ?_⟩
    · have hle_sup : dist x y - f y ≤ ⨆ z : X, dist x z - f z := le_ciSup (hbdd x) y
      linarith [heq x]
    · have hlt_sup : f x - ε < ⨆ y : X, dist x y - f y := by rw [← heq x]; linarith
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sup
      exact ⟨y, hy⟩

/-- Every extremal function satisfies `dist x y ≤ f x + f y` for all `x, y : X`. -/
theorem IsExtremal.dist_le_add {f : X → ℝ} (hf : IsExtremal f) (x y : X) :
    dist x y ≤ f x + f y := hf.1 x y

/-- Every extremal function is nonnegative everywhere. -/
theorem IsExtremal.nonneg {f : X → ℝ} (hf : IsExtremal f) (x : X) : 0 ≤ f x := by
  have h := hf.1 x x; rw [dist_self] at h; linarith

/-- Every extremal function satisfies `f x - f y ≤ dist x y`. -/
theorem IsExtremal.sub_le_dist {f : X → ℝ} (hf : IsExtremal f) (x y : X) :
    f x - f y ≤ dist x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨z, hz⟩ := hf.2 x ε hε
  have hyz := hf.1 y z
  have htri := dist_triangle x y z
  linarith

/-- Every extremal function satisfies `|f x - f y| ≤ dist x y`. -/
theorem IsExtremal.abs_sub_le_dist {f : X → ℝ} (hf : IsExtremal f) (x y : X) :
    |f x - f y| ≤ dist x y :=
  abs_le.mpr ⟨by linarith [hf.sub_le_dist y x, dist_comm x y], hf.sub_le_dist x y⟩

/-- Every extremal function is `1`-Lipschitz. -/
theorem IsExtremal.lipschitzWith_one {f : X → ℝ} (hf : IsExtremal f) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using hf.abs_sub_le_dist x y

/-- Every extremal function is continuous. -/
theorem IsExtremal.continuous {f : X → ℝ} (hf : IsExtremal f) : Continuous f :=
  hf.lipschitzWith_one.continuous

/-- Every extremal function `f` satisfies `|f x - dist x x₀| ≤ f x₀` for all `x₀, x : X`. -/
theorem IsExtremal.abs_sub_dist_le {f : X → ℝ} (hf : IsExtremal f) (x₀ x : X) :
    |f x - dist x x₀| ≤ f x₀ :=
  abs_le.mpr ⟨by linarith [hf.1 x x₀], by linarith [hf.sub_le_dist x x₀]⟩

/-- Any extremal function vanishing at `x₀` coincides identically with `dist · x₀`. -/
theorem IsExtremal.eq_dist_of_zero {f : X → ℝ} (hf : IsExtremal f) {x₀ : X} (hx₀ : f x₀ = 0)
    (x : X) : f x = dist x x₀ := by
  have h := hf.abs_sub_dist_le x₀ x
  rw [hx₀] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Any two extremal functions `f, g` satisfy `|f x - g x| ≤ f x₀ + g x₀` uniformly over
`x : X` for every basepoint `x₀ : X`. -/
theorem IsExtremal.abs_sub_le_add {f g : X → ℝ} (hf : IsExtremal f) (hg : IsExtremal g)
    (x₀ x : X) : |f x - g x| ≤ f x₀ + g x₀ := by
  calc |f x - g x| = |(f x - dist x x₀) - (g x - dist x x₀)| := by ring_nf
    _ ≤ |f x - dist x x₀| + |g x - dist x x₀| := abs_sub _ _
    _ ≤ f x₀ + g x₀ := add_le_add (hf.abs_sub_dist_le x₀ x) (hg.abs_sub_dist_le x₀ x)

/-- For any two extremal functions `f, g`, the range of `x ↦ |f x - g x|` is bounded above
even if `X` is unbounded. -/
theorem IsExtremal.bddAbove_abs_sub {f g : X → ℝ} (hf : IsExtremal f) (hg : IsExtremal g) :
    BddAbove (Set.range fun x : X ↦ |f x - g x|) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp [Set.range_eq_empty]
  · exact ⟨f x₀ + g x₀, by rintro _ ⟨x, rfl⟩; exact hf.abs_sub_le_add hg x₀ x⟩

/-- Every distance-to-a-point function `x ↦ dist x x₀` is extremal. -/
theorem IsExtremal.dist_self (x₀ : X) : IsExtremal (fun x : X ↦ dist x x₀) :=
  ⟨fun x y ↦ dist_triangle_right x y x₀,
    fun x ε hε ↦ ⟨x₀, by simp only [_root_.dist_self, sub_zero]; linarith⟩⟩

/-- On a `BoundedSpace`, every extremal function is bounded above by `Metric.diam univ`. -/
theorem IsExtremal.le_diam_univ [BoundedSpace X] {f : X → ℝ} (hf : IsExtremal f) (x : X) :
    f x ≤ Metric.diam (Set.univ : Set X) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hy⟩ := hf.2 x ε hε
  have hle : dist x y ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ y)
  linarith [hf.nonneg y]

end Extremal

/-! ### The Isbell Hull and Canonical Isometric Embedding -/

section Hull

/-- The *Isbell hyperconvex (injective) hull* of a metric space `X`, whose elements are the
extremal functions `f : X → ℝ`. -/
structure IsbellHull (X : Type*) [MetricSpace X] where
  /-- The underlying extremal function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Extremality certificate for `toFun`. -/
  isExtremal' : IsExtremal toFun

namespace IsbellHull
variable {X : Type*} [MetricSpace X]

/-- Coercion of elements of `IsbellHull X` to functions `X → ℝ`. -/
instance instFunLike : FunLike (IsbellHull X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : IsbellHull X) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : X → ℝ) (hf : IsExtremal f) :
    ⇑(⟨f, hf⟩ : IsbellHull X) = f := rfl

/-- Pointwise extensionality for `IsbellHull X`. -/
@[ext] theorem ext {f g : IsbellHull X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every element of `IsbellHull X` is an extremal function. -/
theorem isExtremal (f : IsbellHull X) : IsExtremal f := f.isExtremal'

/-- Every element of `IsbellHull X` is nonnegative everywhere. -/
theorem nonneg (f : IsbellHull X) (x : X) : 0 ≤ f x := f.isExtremal.nonneg x

/-- Every element of `IsbellHull X` satisfies `dist x y ≤ f x + f y`. -/
theorem dist_le_add (f : IsbellHull X) (x y : X) : dist x y ≤ f x + f y :=
  f.isExtremal.dist_le_add x y

/-- Every element of `IsbellHull X` is `1`-Lipschitz. -/
theorem lipschitzWith_one (f : IsbellHull X) : LipschitzWith 1 f :=
  f.isExtremal.lipschitzWith_one

/-- Every element of `IsbellHull X` is continuous. -/
theorem continuous (f : IsbellHull X) : Continuous f :=
  f.isExtremal.continuous

/-- The uniform distance on `IsbellHull X` is well-defined and finite because `|f x - g x|` is
uniformly bounded above even when `X` is unbounded. -/
noncomputable instance instMetricSpace : MetricSpace (IsbellHull X) where
  dist f g := ⨆ x : X, |f x - g x|
  dist_self f := by simp
  dist_comm f g := by simp only [abs_sub_comm]
  dist_triangle f g h := by
    rcases isEmpty_or_nonempty X with _ | _
    · simp
    · refine ciSup_le fun x ↦ ?_
      have hfg : |f x - g x| ≤ ⨆ y : X, |f y - g y| :=
        le_ciSup (f.isExtremal.bddAbove_abs_sub g.isExtremal) x
      have hgh : |g x - h x| ≤ ⨆ y : X, |g y - h y| :=
        le_ciSup (g.isExtremal.bddAbove_abs_sub h.isExtremal) x
      calc |f x - h x| ≤ |f x - g x| + |g x - h x| := abs_sub_le (f x) (g x) (h x)
        _ ≤ (⨆ y : X, |f y - g y|) + ⨆ y : X, |g y - h y| := add_le_add hfg hgh
  eq_of_dist_eq_zero {f g} hfg := by
    ext x
    have hle : |f x - g x| ≤ 0 :=
      hfg ▸ le_ciSup (f.isExtremal.bddAbove_abs_sub g.isExtremal) x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Definitional unfolding of distance on `IsbellHull X`. -/
theorem dist_def (f g : IsbellHull X) : dist f g = ⨆ x : X, |f x - g x| := rfl

/-- Pointwise evaluation is bounded by distance in `IsbellHull X`. -/
theorem abs_sub_apply_le_dist (f g : IsbellHull X) (x : X) : |f x - g x| ≤ dist f g :=
  le_ciSup (f.isExtremal.bddAbove_abs_sub g.isExtremal) x

/-- Characterization of `dist f g ≤ r` on `IsbellHull X` for `0 ≤ r`. -/
theorem dist_le_iff {f g : IsbellHull X} {r : ℝ} (hr : 0 ≤ r) :
    dist f g ≤ r ↔ ∀ x : X, |f x - g x| ≤ r := by
  refine ⟨fun h x ↦ (abs_sub_apply_le_dist f g x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with _ | _
  · rw [dist_def, iSup_of_empty', Real.sSup_empty]; exact hr
  · exact ciSup_le h

/-- On a nonempty metric space, `dist f g ≤ r` holds iff `|f x - g x| ≤ r` for all `x`. -/
theorem dist_le_iff_of_nonempty [Nonempty X] {f g : IsbellHull X} {r : ℝ} :
    dist f g ≤ r ↔ ∀ x : X, |f x - g x| ≤ r :=
  ⟨fun h x ↦ (abs_sub_apply_le_dist f g x).trans h, fun h ↦ ciSup_le h⟩

/-- Every Isbell hull `IsbellHull X` is nonempty (even when `X` is empty). -/
instance instNonempty : Nonempty (IsbellHull X) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨⟨isEmptyElim, isExtremal_empty _⟩⟩
  · exact ⟨⟨fun x ↦ dist x x₀, IsExtremal.dist_self x₀⟩⟩

/-- When `X` is nontrivial, `IsbellHull X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (IsbellHull X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨⟨⟨fun z ↦ dist z x, IsExtremal.dist_self x⟩,
    ⟨fun z ↦ dist z y, IsExtremal.dist_self y⟩, fun h ↦ hxy ?_⟩⟩
  have hx := DFunLike.congr_fun h x
  simp only [coe_mk, _root_.dist_self] at hx
  exact eq_of_dist_eq_zero hx.symm

end IsbellHull

section Embedding
variable {X : Type*} [MetricSpace X]

/-- The canonical isometric embedding `X → IsbellHull X` sending `x` to `y ↦ dist x y`. -/
def isbellEmbedding (x : X) : IsbellHull X :=
  ⟨fun y ↦ dist x y, by simpa only [dist_comm] using IsExtremal.dist_self x⟩

@[simp, grind =] theorem isbellEmbedding_apply (x y : X) :
    isbellEmbedding x y = dist x y := rfl

/-- Evaluation identity: for every `f : IsbellHull X` and `x : X`,
`dist f (isbellEmbedding x) = f x`. -/
@[simp, grind =] theorem dist_isbellEmbedding_eq (f : IsbellHull X) (x : X) :
    dist f (isbellEmbedding x) = f x := by
  refine le_antisymm ((IsbellHull.dist_le_iff (f.nonneg x)).mpr fun y ↦ ?_) ?_
  · simpa only [isbellEmbedding_apply, dist_comm x y] using f.isExtremal.abs_sub_dist_le x y
  · have h := f.abs_sub_apply_le_dist (isbellEmbedding x) x
    simpa only [isbellEmbedding_apply, dist_self, sub_zero, abs_of_nonneg (f.nonneg x)] using h

/-- Symmetric evaluation identity: `dist (isbellEmbedding x) f = f x`. -/
@[simp] theorem dist_isbellEmbedding_left_eq (x : X) (f : IsbellHull X) :
    dist (isbellEmbedding x) f = f x := by
  rw [dist_comm, dist_isbellEmbedding_eq]

/-- `Metric.isbellEmbedding : X → IsbellHull X` is an isometry. -/
theorem isometry_isbellEmbedding : Isometry (isbellEmbedding (X := X)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_isbellEmbedding_left_eq, isbellEmbedding_apply, dist_comm]

/-- `Metric.isbellEmbedding` is injective. -/
theorem injective_isbellEmbedding : Function.Injective (isbellEmbedding (X := X)) :=
  isometry_isbellEmbedding.injective

end Embedding
end Hull

/-! ### Hyperconvexity and Injective Metric Spaces -/

section Hyperconvexity

private lemma hyperconvex_isbellHull_empty {X : Type*} [MetricSpace X] [IsEmpty X]
    (S : Set (IsbellHull X × ℝ)) (hSpos : ∀ p ∈ S, 0 ≤ p.2) :
    (⋂ p ∈ S, Metric.closedBall p.1 p.2).Nonempty := by
  refine ⟨⟨isEmptyElim, isExtremal_empty _⟩, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall', IsbellHull.dist_def, iSup_of_empty', Real.sSup_empty]
  exact hSpos p hp

private lemma isHyperconvex_of_isometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    (φ : A ≃ᵢ B) (hB : IsHyperconvex B) : IsHyperconvex A := by
  intro S hSpos hSdist
  obtain ⟨w, hw⟩ := hB ((Prod.map φ id) '' S)
    (by rintro _ ⟨p, hp, rfl⟩; exact hSpos p hp)
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        change dist (φ p.1) (φ q.1) ≤ p.2 + q.2
        rw [φ.dist_eq]
        exact hSdist p hp q hq)
  refine ⟨φ.symm w, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
  have hmem := Set.mem_iInter₂.mp hw (φ p.1, p.2) ⟨p, hp, rfl⟩
  rw [Metric.mem_closedBall] at hmem ⊢
  calc dist (φ.symm w) p.1 = dist (φ (φ.symm w)) (φ p.1) := (φ.dist_eq _ _).symm
    _ = dist w (φ p.1) := by rw [φ.apply_symm_apply]
    _ ≤ p.2 := hmem

/-- **Isbell's Theorem**: the Isbell hull `IsbellHull X` of any metric space `X` is hyperconvex. -/
theorem isHyperconvex_isbellHull {X : Type*} [MetricSpace X] :
    IsHyperconvex (IsbellHull X) := by
  classical
  intro S hSpos hSdist
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact hyperconvex_isbellHull_empty S hSpos
  · have : Nonempty X := ⟨x₀⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨isbellEmbedding x₀, by simp⟩
    · let P : Set (X → ℝ) := {h : X → ℝ |
        (∀ p ∈ S, ∀ x : X, p.1 x - p.2 ≤ h x ∧ h x ≤ p.1 x + p.2) ∧
          ∀ x y : X, dist x y ≤ h x + h y}
      have hS_ne : Nonempty S := ⟨⟨p₀, hp₀⟩⟩
      let hUpper : X → ℝ := fun x ↦ ⨅ p : S, (p.val.1 x + p.val.2)
      have hUpper_bdd : ∀ x : X, BddBelow (Set.range fun p : S ↦ p.val.1 x + p.val.2) := fun x ↦
        ⟨0, by rintro _ ⟨p, rfl⟩; linarith [p.val.1.nonneg x, hSpos p.val p.property]⟩
      have hUpper_mem : hUpper ∈ P := by
        refine ⟨fun p hp x ↦ ⟨le_ciInf fun q ↦ ?_, ciInf_le (hUpper_bdd x) ⟨p, hp⟩⟩,
          fun x y ↦ ?_⟩
        · have hsub : p.1 x - q.val.1 x ≤ dist p.1 q.val.1 :=
            (le_abs_self (p.1 x - q.val.1 x)).trans (p.1.abs_sub_apply_le_dist q.val.1 x)
          linarith [hSdist p hp q.val q.property]
        · have hpair : ∀ p q : S, dist x y ≤ (p.val.1 x + p.val.2) + (q.val.1 y + q.val.2) :=
            fun p q ↦ by
              have hp_ext := p.val.1.dist_le_add x y
              have hpq : p.val.1 y - q.val.1 y ≤ dist p.val.1 q.val.1 :=
                (le_abs_self _).trans (p.val.1.abs_sub_apply_le_dist q.val.1 y)
              linarith [hSdist p.val p.property q.val q.property]
          have hstep : ∀ q : S, dist x y - (q.val.1 y + q.val.2) ≤ hUpper x := fun q ↦
            le_ciInf fun p ↦ by linarith [hpair p q]
          have hstep2 : ∀ q : S, dist x y - hUpper x ≤ q.val.1 y + q.val.2 := fun q ↦ by
            linarith [hstep q]
          linarith [le_ciInf hstep2]
      have hchain : ∀ c ⊆ P, IsChain (· ≥ ·) c → ∀ y ∈ c,
          ∃ lb ∈ P, ∀ z ∈ c, lb ≤ z := by
        intro c hc hch y hyc
        have hc_ne : Nonempty c := ⟨⟨y, hyc⟩⟩
        let hInf : X → ℝ := fun x ↦ ⨅ h : c, h.val x
        have hInf_bdd : ∀ x : X, BddBelow (Set.range fun h : c ↦ h.val x) := fun x ↦
          ⟨0, by
            rintro _ ⟨h, rfl⟩
            have h0 := (hc h.property).2 x x
            rw [dist_self] at h0
            linarith⟩
        refine ⟨hInf, ⟨fun p hp x ↦ ⟨le_ciInf fun h ↦ ((hc h.property).1 p hp x).1,
          (ciInf_le (hInf_bdd x) ⟨y, hyc⟩).trans ((hc hyc).1 p hp x).2⟩, fun x u ↦ ?_⟩,
          fun z hzc x ↦ ciInf_le (hInf_bdd x) ⟨z, hzc⟩⟩
        have hcross : ∀ h₁ h₂ : c, dist x u ≤ h₁.val x + h₂.val u := fun h₁ h₂ ↦ by
          rcases hch.total h₁.property h₂.property with h12 | h21
          · linarith [(hc h₂.property).2 x u, h12 x]
          · linarith [(hc h₁.property).2 x u, h21 u]
        have h1 : ∀ h₂ : c, dist x u - h₂.val u ≤ hInf x := fun h₂ ↦
          le_ciInf fun h₁ ↦ by linarith [hcross h₁ h₂]
        have h2 : ∀ h₂ : c, dist x u - hInf x ≤ h₂.val u := fun h₂ ↦ by linarith [h1 h₂]
        linarith [le_ciInf h2]
      obtain ⟨h, -, hh_mem, hh_min⟩ := zorn_ge_nonempty₀ P hchain hUpper hUpper_mem
      have hh_ext : IsExtremal h := by
        refine ⟨hh_mem.2, ?_⟩
        by_contra hnot
        push Not at hnot
        obtain ⟨z₀, ε, hε, hz₀⟩ := hnot
        let m : ℝ := ⨆ y : X, dist z₀ y - h y
        have hm_bdd : BddAbove (Set.range fun y : X ↦ dist z₀ y - h y) :=
          ⟨h z₀ - ε, by rintro _ ⟨y, rfl⟩; exact hz₀ y⟩
        have hm_le : m ≤ h z₀ - ε := ciSup_le hz₀
        let m' : ℝ := max 0 m
        have hh_z₀_pos : 0 < h z₀ := by
          have hself := hz₀ z₀
          rw [dist_self, zero_sub] at hself
          linarith
        have hm'_lt : m' < h z₀ := max_lt hh_z₀_pos (by linarith)
        let h' : X → ℝ := Function.update h z₀ m'
        have hh'_mem : h' ∈ P := by
          refine ⟨fun p hp x ↦ ?_, fun x y ↦ ?_⟩
          · by_cases hx : x = z₀
            · rw [hx]
              refine ⟨?_, ?_⟩
              · have hp_le_m : p.1 z₀ - p.2 ≤ m := by
                  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
                  obtain ⟨y, hy⟩ := p.1.isExtremal.2 z₀ δ hδ
                  have hhy := (hh_mem.1 p hp y).2
                  have hmy : dist z₀ y - h y ≤ m := le_ciSup hm_bdd y
                  linarith
                simpa only [h', Function.update_self] using hp_le_m.trans (le_max_right 0 m)
              · simpa only [h', Function.update_self] using
                  hm'_lt.le.trans (hh_mem.1 p hp z₀).2
            · simpa only [h', Function.update_of_ne hx] using hh_mem.1 p hp x
          · by_cases hx : x = z₀ <;> by_cases hy : y = z₀
            · rw [hx, hy]
              simpa only [h', Function.update_self, dist_self] using
                add_nonneg (le_max_left 0 m) (le_max_left 0 m)
            · have hmy : dist z₀ y - h y ≤ m := le_ciSup hm_bdd y
              simp only [h', hx, Function.update_self, Function.update_of_ne hy]
              linarith [le_max_right 0 m]
            · have hmx : dist z₀ x - h x ≤ m := le_ciSup hm_bdd x
              simp only [h', hy, Function.update_of_ne hx, Function.update_self]
              rw [dist_comm] at hmx
              linarith [le_max_right 0 m]
            · simpa only [h', Function.update_of_ne hx, Function.update_of_ne hy] using
                hh_mem.2 x y
        have hh'_le : h' ≤ h := fun x ↦ by
          by_cases hx : x = z₀
          · simp only [h', hx, Function.update_self]; exact hm'_lt.le
          · simp only [h', Function.update_of_ne hx, le_rfl]
        have hcontra := hh_min hh'_mem hh'_le z₀
        simp only [h', Function.update_self] at hcontra
        linarith
      refine ⟨⟨h, hh_ext⟩, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      rw [Metric.mem_closedBall', IsbellHull.dist_le_iff (hSpos p hp)]
      intro x
      change |p.1 x - h x| ≤ p.2
      exact abs_le.mpr ⟨by linarith [(hh_mem.1 p hp x).2], by linarith [(hh_mem.1 p hp x).1]⟩

/-- Transport of hyperconvexity across an isometric equivalence. -/
theorem _root_.IsometryEquiv.isHyperconvex_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : IsHyperconvex X ↔ IsHyperconvex Y :=
  ⟨fun hX ↦ isHyperconvex_of_isometryEquiv e.symm hX,
    fun hY ↦ isHyperconvex_of_isometryEquiv e hY⟩

/-- Every element of `IsbellHull X` lies in the image of `isbellEmbedding` when `X` is
hyperconvex. -/
theorem IsHyperconvex.surjective_isbellEmbedding {X : Type*} [MetricSpace X]
    (hX : IsHyperconvex X) : Function.Surjective (isbellEmbedding (X := X)) := by
  intro f
  let S : Set (X × ℝ) := Set.range fun x : X ↦ (x, f x)
  obtain ⟨z, hz⟩ := hX S
    (by rintro _ ⟨x, rfl⟩; exact f.nonneg x)
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact f.dist_le_add x y)
  refine ⟨z, IsbellHull.ext fun x ↦ ?_⟩
  have hle : dist x z ≤ f x := by
    have hzx := Set.mem_iInter₂.mp hz (x, f x) ⟨x, rfl⟩
    rwa [Metric.mem_closedBall, dist_comm] at hzx
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · simpa only [isbellEmbedding_apply, dist_comm] using hle
  · obtain ⟨y, hy⟩ := f.isExtremal.2 x ε hε
    have hzy : dist z y ≤ f y := by
      have hz_mem := Set.mem_iInter₂.mp hz (y, f y) ⟨y, rfl⟩
      dsimp only at hz_mem
      rwa [Metric.mem_closedBall] at hz_mem
    have htri := dist_triangle x z y
    rw [dist_comm x z] at htri
    simp only [isbellEmbedding_apply]
    linarith

/-- A metric space is hyperconvex if and only if `Metric.isbellEmbedding` is surjective. -/
theorem isHyperconvex_iff_surjective_isbellEmbedding {X : Type*} [MetricSpace X] :
    IsHyperconvex X ↔ Function.Surjective (isbellEmbedding (X := X)) := by
  refine ⟨fun hX ↦ hX.surjective_isbellEmbedding, fun hsurj ↦ ?_⟩
  let e : X ≃ᵢ IsbellHull X :=
    { toEquiv := Equiv.ofBijective isbellEmbedding ⟨injective_isbellEmbedding, hsurj⟩
      isometry_toFun := isometry_isbellEmbedding }
  exact (e.isHyperconvex_iff).mpr isHyperconvex_isbellHull

/-- Canonical isometric equivalence `X ≃ᵢ IsbellHull X` for any hyperconvex metric space `X`. -/
noncomputable def IsHyperconvex.isometryEquivIsbellHull {X : Type*} [MetricSpace X]
    (hX : IsHyperconvex X) : X ≃ᵢ IsbellHull X where
  toEquiv := Equiv.ofBijective isbellEmbedding
    ⟨injective_isbellEmbedding, hX.surjective_isbellEmbedding⟩
  isometry_toFun := isometry_isbellEmbedding

private structure LipschitzExt {Z Y : Type*} [PseudoMetricSpace Z] [MetricSpace Y]
    (K : ℝ≥0) (s : Set Z) (f : Z → Y) where
  dom : Set Z
  fn : Z → Y
  sub : s ⊆ dom
  eq_on : Set.EqOn f fn s
  lip : LipschitzOnWith K fn dom

private instance {Z Y : Type*} [PseudoMetricSpace Z] [MetricSpace Y]
    (K : ℝ≥0) (s : Set Z) (f : Z → Y) : Preorder (LipschitzExt K s f) where
  le p q := p.dom ⊆ q.dom ∧ Set.EqOn p.fn q.fn p.dom
  le_refl _ := ⟨Subset.rfl, Set.eqOn_refl _ _⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun z hz ↦ (hpq.2 hz).trans (hqr.2 (hpq.1 hz))⟩

/-- **Aronszajn--Panitchpakdi Extension Theorem**: every `K`-Lipschitz map defined on a subset
`s : Set Z` of a pseudometric space `Z` taking values in a hyperconvex metric space `Y` extends to
a global `K`-Lipschitz map `Z → Y`. -/
theorem IsHyperconvex.exists_lipschitzWith_extend {Z Y : Type*} [PseudoMetricSpace Z]
    [MetricSpace Y] (hY : IsHyperconvex Y) {s : Set Z} {f : Z → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ g : Z → Y, LipschitzWith K g ∧ Set.EqOn f g s := by
  classical
  let p₀ : LipschitzExt K s f := ⟨s, f, Subset.rfl, Set.eqOn_refl _ _, hf⟩
  have hchain : ∀ c : Set (LipschitzExt K s f), IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
    intro c hc ⟨y, hyc⟩
    obtain ⟨y₀⟩ := hY.nonempty
    let D : Set Z := ⋃ p ∈ c, p.dom
    let g : Z → Y := fun z ↦
      if hz : ∃ p ∈ c, z ∈ p.dom then hz.choose.fn z else y₀
    have hg_eq : ∀ p ∈ c, Set.EqOn g p.fn p.dom := fun p hpc z hz ↦ by
      have hex : ∃ q ∈ c, z ∈ q.dom := ⟨p, hpc, hz⟩
      simp only [g, hex, ↓reduceDIte]
      rcases hc.total hex.choose_spec.1 hpc with hle | hle
      · exact hle.2 hex.choose_spec.2
      · exact (hle.2 hz).symm
    have hD_sub : s ⊆ D := fun z hz ↦ Set.mem_biUnion hyc (y.sub hz)
    have hD_eq : Set.EqOn f g s := fun z hz ↦
      (y.eq_on hz).trans (hg_eq y hyc (y.sub hz)).symm
    have hD_lip : LipschitzOnWith K g D := by
      intro x hx z hz
      obtain ⟨p, hpc, hxp⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨q, hqc, hzq⟩ := Set.mem_iUnion₂.mp hz
      rcases hc.total hpc hqc with hpq | hqp
      · rw [hg_eq q hqc (hpq.1 hxp), hg_eq q hqc hzq]
        exact q.lip (hpq.1 hxp) hzq
      · rw [hg_eq p hpc hxp, hg_eq p hpc (hqp.1 hzq)]
        exact p.lip hxp (hqp.1 hzq)
    refine ⟨⟨D, g, hD_sub, hD_eq, hD_lip⟩, fun p hpc ↦
      ⟨fun z hz ↦ Set.mem_biUnion hpc hz, fun z hz ↦ (hg_eq p hpc hz).symm⟩⟩
  obtain ⟨m, -, hm_max⟩ := zorn_le_nonempty₀ (Set.univ : Set (LipschitzExt K s f))
    (fun c _ hc y hy ↦ by
      obtain ⟨ub, hub⟩ := hchain c hc ⟨y, hy⟩
      exact ⟨ub, Set.mem_univ _, hub⟩) p₀ (Set.mem_univ p₀)
  have hm_univ : m.dom = Set.univ := by
    by_contra hne
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Z, z₀ ∉ m.dom := by
      by_contra hno; push Not at hno; exact hne (Set.eq_univ_iff_forall.mpr hno)
    let S : Set (Y × ℝ) := (fun z : m.dom ↦ (m.fn z.val, (K : ℝ) * dist z₀ z.val)) '' Set.univ
    obtain ⟨y₀, hy₀⟩ := hY S
      (by rintro _ ⟨z, _, rfl⟩; exact mul_nonneg K.coe_nonneg dist_nonneg)
      (by rintro _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩
          have h1 := m.lip.dist_le_mul z₁.val z₁.property z₂.val z₂.property
          have h2 : dist z₁.val z₂.val ≤ dist z₀ z₁.val + dist z₀ z₂.val :=
            dist_triangle_left _ _ _
          have hmul : (K : ℝ) * dist z₁.val z₂.val ≤
              (K : ℝ) * dist z₀ z₁.val + (K : ℝ) * dist z₀ z₂.val := by
            calc (K : ℝ) * dist z₁.val z₂.val ≤
                  (K : ℝ) * (dist z₀ z₁.val + dist z₀ z₂.val) :=
                  mul_le_mul_of_nonneg_left h2 K.coe_nonneg
              _ = _ := mul_add _ _ _
          exact h1.trans hmul)
    let D' : Set Z := insert z₀ m.dom
    let g' : Z → Y := Function.update m.fn z₀ y₀
    have hg'_eq : Set.EqOn m.fn g' m.dom := fun z hz ↦ by
      have hne' : z ≠ z₀ := fun h ↦ hz₀ (h ▸ hz)
      simp only [g', Function.update_of_ne hne']
    have hg'_lip : LipschitzOnWith K g' D' := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rcases Set.mem_insert_iff.mp hx with rfl | hxm <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hym
      · simp
      · have hmem := Set.mem_iInter₂.mp hy₀ (m.fn y, (K : ℝ) * dist x y) ⟨⟨y, hym⟩, trivial, rfl⟩
        rw [Metric.mem_closedBall] at hmem
        simpa only [g', Function.update_self, hg'_eq hym] using hmem
      · have hmem := Set.mem_iInter₂.mp hy₀ (m.fn x, (K : ℝ) * dist y x) ⟨⟨x, hxm⟩, trivial, rfl⟩
        rw [Metric.mem_closedBall, dist_comm] at hmem
        simpa only [g', Function.update_self, hg'_eq hxm, dist_comm x y] using hmem
      · simpa only [hg'_eq hxm, hg'_eq hym] using m.lip.dist_le_mul x hxm y hym
    let m' : LipschitzExt K s f :=
      ⟨D', g', m.sub.trans (Set.subset_insert _ _),
        fun z hz ↦ (m.eq_on hz).trans (hg'_eq (m.sub hz)), hg'_lip⟩
    have hle : m ≤ m' := ⟨Set.subset_insert _ _, hg'_eq⟩
    exact hz₀ ((hm_max.le_of_ge (Set.mem_univ m') hle).1 (Set.mem_insert _ _))
  refine ⟨m.fn, ?_, m.eq_on⟩
  rw [← lipschitzOnWith_univ, ← hm_univ]
  exact m.lip

/-- Every hyperconvex metric space `Y` admits a `1`-Lipschitz retraction from any pseudometric
space `Z` into which `Y` embeds isometrically. -/
theorem IsHyperconvex.exists_lipschitzWith_retraction {Y Z : Type*} [MetricSpace Y]
    [PseudoMetricSpace Z] (hY : IsHyperconvex Y) {ι : Y → Z} (hι : Isometry ι) :
    ∃ r : Z → Y, LipschitzWith 1 r ∧ ∀ y : Y, r (ι y) = y := by
  classical
  have : Nonempty Y := hY.nonempty
  have hleft := Function.leftInverse_invFun hι.injective
  have hlip : LipschitzOnWith 1 (Function.invFun ι) (Set.range ι) := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    simp only [hleft y₁, hleft y₂, ENNReal.coe_one, one_mul, hι.edist_eq, le_rfl]
  obtain ⟨r, hr_lip, hr_eq⟩ := hY.exists_lipschitzWith_extend hlip
  exact ⟨r, hr_lip, fun y ↦ by rw [← hr_eq (Set.mem_range_self y), hleft y]⟩

/-- Universal extension property of the Isbell hull: every `K`-Lipschitz map `f : X → Y` into a
hyperconvex metric space `Y` factors through `isbellEmbedding : X → IsbellHull X` via a
`K`-Lipschitz map `g : IsbellHull X → Y`. -/
theorem exists_lipschitzWith_factor_isbellHull {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hY : IsHyperconvex Y) {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ g : IsbellHull X → Y, LipschitzWith K g ∧ ∀ x : X, g (isbellEmbedding x) = f x := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · obtain ⟨y₀⟩ := hY.nonempty
    exact ⟨fun _ ↦ y₀, LipschitzWith.const' y₀, fun x ↦ isEmptyElim x⟩
  · have : Nonempty X := ⟨x₀⟩
    have hleft := Function.leftInverse_invFun (injective_isbellEmbedding (X := X))
    let f₀ : IsbellHull X → Y := f ∘ Function.invFun (isbellEmbedding (X := X))
    have hlip : LipschitzOnWith K f₀ (Set.range (isbellEmbedding (X := X))) := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
      simp only [f₀, Function.comp_apply, hleft x₁, hleft x₂, isometry_isbellEmbedding.edist_eq]
      exact hf x₁ x₂
    obtain ⟨g, hg_lip, hg_eq⟩ := hY.exists_lipschitzWith_extend hlip
    exact ⟨g, hg_lip, fun x ↦ by
      simpa only [f₀, Function.comp_apply, hleft x] using (hg_eq (Set.mem_range_self x)).symm⟩

end Hyperconvexity

/-! ### Compactness, Properness, and Normal Structure -/

section CompactAndNormal
variable {X : Type*} [MetricSpace X]

private def toBoundedContinuousFunction [CompactSpace X] (f : IsbellHull X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨f, f.continuous⟩

private theorem isometry_toBoundedContinuousFunction [CompactSpace X] :
    Isometry (toBoundedContinuousFunction (X := X)) :=
  Isometry.of_dist_eq fun f g ↦ by
    rw [BoundedContinuousFunction.dist_eq_iSup, IsbellHull.dist_def]
    simp only [toBoundedContinuousFunction, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, Real.dist_eq]

private theorem isClosed_range_toBoundedContinuousFunction [CompactSpace X] :
    IsClosed (Set.range (toBoundedContinuousFunction (X := X))) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun g hg ↦ ?_) subset_closure
  have hg_ext : IsExtremal (g : X → ℝ) := by
    refine ⟨fun x y ↦ ?_, fun x ε hε ↦ ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨f, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hg (ε / 2) (half_pos hε)
      have hx : |g x - f x| < ε / 2 :=
        (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hdist
      have hy : |g y - f y| < ε / 2 :=
        (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt hdist
      rw [abs_lt] at hx hy
      linarith [f.dist_le_add x y]
    · obtain ⟨_, ⟨f, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hg (ε / 3) (by positivity)
      obtain ⟨y, hy⟩ := f.isExtremal.2 x (ε / 3) (by positivity)
      have hx : |g x - f x| < ε / 3 :=
        (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hdist
      have hy_dist : |g y - f y| < ε / 3 :=
        (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt hdist
      rw [abs_lt] at hx hy_dist
      exact ⟨y, by linarith⟩
  refine ⟨⟨g, hg_ext⟩, ?_⟩
  ext x
  rfl

/-- The Isbell hull `IsbellHull X` of a compact metric space `X` is compact. -/
theorem compactSpace_isbellHull [CompactSpace X] : CompactSpace (IsbellHull X) := by
  let ι := toBoundedContinuousFunction (X := X)
  let s : Set ℝ := Set.Icc 0 (Metric.diam (Set.univ : Set X))
  have hs : IsCompact s := isCompact_Icc
  have hin_s : ∀ (f : X →ᵇ ℝ) (x : X), f ∈ Set.range ι → f x ∈ s := by
    rintro _ x ⟨f, rfl⟩
    exact ⟨f.nonneg x, f.isExtremal.le_diam_univ x⟩
  have hequi : Equicontinuous ((↑) : (Set.range ι) → X → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun x y ⟨_, ⟨f, rfl⟩⟩ ↦ ?_
    simpa only [ι, id_eq, Real.dist_eq, toBoundedContinuousFunction,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
      f.isExtremal.abs_sub_le_dist x y
  have hcomp : IsCompact (Set.range ι) :=
    BoundedContinuousFunction.arzela_ascoli₂ s hs (Set.range ι)
      isClosed_range_toBoundedContinuousFunction hin_s hequi
  rw [← isCompact_univ_iff]
  rw [(isometry_toBoundedContinuousFunction (X := X)).isEmbedding.isInducing.isCompact_iff]
  simpa only [Set.image_univ] using hcomp

/-- Registered `CompactSpace` instance for `IsbellHull X` when `X` is compact. -/
instance IsbellHull.instCompactSpace [CompactSpace X] : CompactSpace (IsbellHull X) :=
  compactSpace_isbellHull

/-- When `X` is bounded, `IsbellHull X` is also bounded (with `dist f g ≤ Metric.diam univ`). -/
instance IsbellHull.instBoundedSpace [BoundedSpace X] : BoundedSpace (IsbellHull X) := by
  rw [boundedSpace_iff]
  refine ⟨Metric.diam (Set.univ : Set X), fun f g ↦ ?_⟩
  rw [IsbellHull.dist_le_iff Metric.diam_nonneg]
  intro x
  exact abs_le.mpr ⟨by linarith [f.nonneg x, g.isExtremal.le_diam_univ x],
    by linarith [g.nonneg x, f.isExtremal.le_diam_univ x]⟩

/-- When `X` is bounded, `IsbellHull X` has the same global diameter as `X`. -/
theorem diam_univ_isbellHull [BoundedSpace X] :
    Metric.diam (Set.univ : Set (IsbellHull X)) = Metric.diam (Set.univ : Set X) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun f _ g _ ↦ ?_
    rw [IsbellHull.dist_le_iff Metric.diam_nonneg]
    intro x
    exact abs_le.mpr ⟨by linarith [f.nonneg x, g.isExtremal.le_diam_univ x],
      by linarith [g.nonneg x, f.isExtremal.le_diam_univ x]⟩
  · rw [← isometry_isbellEmbedding.diam_image (Set.univ : Set X)]
    exact Metric.diam_mono (Set.subset_univ _) BoundedSpace.bounded_univ

/-- The Isbell hull `IsbellHull X` of a compact metric space `X` is proper. -/
theorem properSpace_isbellHull [CompactSpace X] : ProperSpace (IsbellHull X) :=
  inferInstance

/-- The Isbell hull of a subsingleton metric space is a subsingleton. -/
theorem subsingleton_isbellHull_of_subsingleton [Subsingleton X] :
    Subsingleton (IsbellHull X) := by
  refine ⟨fun f g ↦ IsbellHull.ext fun x ↦ ?_⟩
  have hzero : ∀ h : IsbellHull X, h x = 0 := fun h ↦ by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (h.nonneg x)
    obtain ⟨y, hy⟩ := h.isExtremal.2 x ε hε
    rw [Subsingleton.elim y x, dist_self, zero_sub] at hy
    linarith [h.nonneg x]
  rw [hzero f, hzero g]

/-- On any subsingleton metric space `X`, `metricNormalCoeff (IsbellHull X) = 0`. -/
theorem metricNormalCoeff_isbellHull_of_subsingleton [Subsingleton X] :
    metricNormalCoeff (IsbellHull X) = 0 := by
  have : Subsingleton (IsbellHull X) := subsingleton_isbellHull_of_subsingleton
  exact metricNormalCoeff_eq_zero_of_subsingleton (IsbellHull X)

/-- On any nontrivial metric space `X`, `metricNormalCoeff (IsbellHull X) = 1 / 2`. -/
theorem metricNormalCoeff_isbellHull_of_nontrivial [Nontrivial X] :
    metricNormalCoeff (IsbellHull X) = 1 / 2 :=
  isHyperconvex_isbellHull.metricNormalCoeff_eq_half

end CompactAndNormal

/-! ### Concrete Witnesses and Extremal Benchmarks -/

section Witnesses

private lemma bool_extremal_add_eq_one (f : @IsbellHull Bool discreteBoolMetric) :
    f false + f true = 1 := by
  let _ : MetricSpace Bool := discreteBoolMetric
  have hge : 1 ≤ f false + f true := by
    simpa only [discreteBoolMetric_dist, Bool.false_eq_true, ↓reduceIte] using
      f.dist_le_add false true
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hge
  by_cases h0 : 0 < f false
  · obtain ⟨y, hy⟩ := f.isExtremal.2 false (min ε (2 * f false)) (lt_min hε (by linarith))
    cases y with
    | false =>
      simp only [discreteBoolMetric_dist, ↓reduceIte, zero_sub] at hy
      linarith [min_le_right ε (2 * f false)]
    | true =>
      simp only [discreteBoolMetric_dist, Bool.false_eq_true, ↓reduceIte] at hy
      linarith [min_le_left ε (2 * f false)]
  · have hf0 : f false = 0 := le_antisymm (not_lt.mp h0) (f.nonneg false)
    have hft : 1 ≤ f true := by linarith
    obtain ⟨y, hy⟩ := f.isExtremal.2 true (min ε 1) (lt_min hε zero_lt_one)
    cases y with
    | false =>
      simp only [discreteBoolMetric_dist, Bool.true_eq_false, ↓reduceIte] at hy
      linarith [min_le_left ε (1 : ℝ)]
    | true =>
      simp only [discreteBoolMetric_dist, ↓reduceIte, zero_sub] at hy
      linarith [min_le_right ε (1 : ℝ)]

/-- Under `Metric.discreteBoolMetric`, the Isbell hull `IsbellHull Bool` is isometrically
equivalent to the closed unit interval `[0, 1]`. -/
noncomputable def isometryEquivIsbellHullBoolIcc :
    @IsometryEquiv (@IsbellHull Bool discreteBoolMetric) (Set.Icc (0 : ℝ) 1)
      (@IsbellHull.instMetricSpace Bool discreteBoolMetric).toPseudoEMetricSpace
      inferInstance :=
  let _ : MetricSpace Bool := discreteBoolMetric
  { toFun := fun f ↦ ⟨f false, f.nonneg false, by
      have h := bool_extremal_add_eq_one f
      linarith [f.nonneg true]⟩
    invFun := fun t ↦ ⟨fun b ↦ if b then 1 - t.val else t.val, by
      refine ⟨fun x y ↦ ?_, fun x ε hε ↦ ?_⟩
      · cases x <;> cases y <;> simp only [discreteBoolMetric_dist, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte] <;> linarith [t.property.1, t.property.2]
      · cases x with
        | false =>
          refine ⟨true, ?_⟩
          simp only [discreteBoolMetric_dist, Bool.false_eq_true, ↓reduceIte]
          linarith
        | true =>
          refine ⟨false, ?_⟩
          simp only [discreteBoolMetric_dist, Bool.true_eq_false, ↓reduceIte,
            Bool.false_eq_true]
          linarith⟩
    left_inv := fun f ↦ by
      ext b
      cases b with
      | false => rfl
      | true =>
        simp only [IsbellHull.coe_mk, ↓reduceIte]
        linarith [bool_extremal_add_eq_one f]
    right_inv := fun t ↦ by ext; rfl
    isometry_toFun := Isometry.of_dist_eq fun f g ↦ by
      rw [IsbellHull.dist_def, Subtype.dist_eq, Real.dist_eq]
      have hf := bool_extremal_add_eq_one f
      have hg := bool_extremal_add_eq_one g
      have htrue : |f true - g true| = |f false - g false| := by
        rw [show f true - g true = -(f false - g false) by linarith, abs_neg]
      refine le_antisymm (le_ciSup (f.isExtremal.bddAbove_abs_sub g.isExtremal) false)
        (ciSup_le fun b ↦ ?_)
      cases b <;> simp [htrue] }

/-- Positive nontrivial witness: `IsbellHull Bool` under `discreteBoolMetric` is compact. -/
theorem compactSpace_isbellHull_bool :
    @CompactSpace (@IsbellHull Bool discreteBoolMetric)
      (@IsbellHull.instMetricSpace Bool discreteBoolMetric).toUniformSpace.toTopologicalSpace :=
  @compactSpace_isbellHull Bool discreteBoolMetric _

/-- Positive nontrivial witness: `IsbellHull Bool` under `discreteBoolMetric` is proper. -/
theorem properSpace_isbellHull_bool :
    @ProperSpace (@IsbellHull Bool discreteBoolMetric)
      (@IsbellHull.instMetricSpace Bool discreteBoolMetric).toPseudoMetricSpace :=
  @properSpace_isbellHull Bool discreteBoolMetric _

/-- Positive nontrivial witness: `IsbellHull Bool` under `discreteBoolMetric` is hyperconvex. -/
theorem isHyperconvex_isbellHull_bool :
    @IsHyperconvex (@IsbellHull Bool discreteBoolMetric)
      (@IsbellHull.instMetricSpace Bool discreteBoolMetric) :=
  @isHyperconvex_isbellHull Bool discreteBoolMetric

/-- Positive nontrivial witness: `IsbellHull Bool` under `discreteBoolMetric` is nontrivial. -/
theorem nontrivial_isbellHull_bool : Nontrivial (@IsbellHull Bool discreteBoolMetric) :=
  @IsbellHull.instNontrivial Bool discreteBoolMetric _

/-- Positive nontrivial witness: `IsbellHull Bool` under `discreteBoolMetric` has
`metricNormalCoeff = 1 / 2` (contrasted with `metricNormalCoeff_bool_eq_one`). -/
theorem metricNormalCoeff_isbellHull_bool_eq_half :
    @metricNormalCoeff (@IsbellHull Bool discreteBoolMetric)
      (@IsbellHull.instMetricSpace Bool discreteBoolMetric) = 1 / 2 :=
  @metricNormalCoeff_isbellHull_of_nontrivial Bool discreteBoolMetric _

/-- Negative benchmark: on `Bool` with `discreteBoolMetric`, the constant function `1` is
`1`-Lipschitz and satisfies `dist x y ≤ 1 + 1`, yet fails to be extremal. -/
theorem not_isExtremal_const_one_bool :
    ¬ @IsExtremal Bool discreteBoolMetric.toPseudoMetricSpace (fun _ ↦ 1) := by
  intro h
  obtain ⟨y, hy⟩ := h.2 false (1 / 2) (by norm_num)
  cases y <;> simp [discreteBoolMetric_dist] at hy <;> linarith

/-- Negative benchmark: on `ℝ`, the constant zero function `fun _ : ℝ ↦ 0` satisfies
`∀ x : ℝ, 0 = ⨆ y : ℝ, dist x y - 0` via the unbounded-`sSup` default `0`, yet is not extremal. -/
theorem not_isExtremal_zero_real :
    (∀ x : ℝ, (0 : ℝ) = ⨆ y : ℝ, dist x y - 0) ∧ ¬ IsExtremal (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨fun x ↦ (Real.sSup_of_not_bddAbove ?_).symm, fun h ↦ ?_⟩
  · rintro ⟨M, hM⟩
    have hmem : dist x (x + (|M| + 1)) - 0 ≤ M := hM ⟨x + (|M| + 1), rfl⟩
    rw [Real.dist_eq, show x - (x + (|M| + 1)) = -(|M| + 1) by ring, abs_neg,
      abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self M]
  · have h1 := h.1 0 1
    rw [Real.dist_eq] at h1
    norm_num at h1

end Witnesses

end Metric
