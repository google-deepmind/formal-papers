module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James

/-!
# Admissible Hulls, Normal Structure Coefficients, and Hyperconvex Metric Spaces

For a subset $C$ of a pseudometric space $(X, d)$, the *relative radius* of $C$ at $x \in X$
is $r(x, C) := \sup_{y \in C} d(x, y) \in [0, \infty]$ (`Metric.relativeRadius`, real-valued
version `Metric.relRadius`), and the *Chebyshev radius* of $C$ is
$r(C) := \inf_{x \in C} r(x, C)$ (`Metric.chebyshevRadius`, real-valued version
`Metric.chebRadius`). A nonempty subset $A \subseteq X$ is *admissible* (`Metric.IsAdmissible`) if
it can be written as a nonempty intersection of positive-radius closed balls, and the
*admissible hull* `Metric.admissibleHull C` is the intersection of all positive-radius closed balls
containing $C$.

The *metric normal coefficient* $\tilde{N}(X)$ (`Metric.metricNormalCoeff`) and *Banach normal
coefficient* $N(E)$ (`Metric.banachNormalCoeff`) measure the supremum ratio
$r(A) / \mathrm{diam}(A)$ over nontrivial admissible sets and nontrivial closed bounded convex
sets, respectively. Maluta's reflexivity theorem
(`Metric.surjective_inclusionInDoubleDual_of_banachNormalCoeff_lt_one`) shows that every real
Banach space with $N(E) < 1$ is reflexive, while every nontrivial hyperconvex metric space
(`Metric.IsHyperconvex`) attains the minimal normal coefficient $\tilde{N}(X) = 1/2$.

## Main declarations

- `Metric.relativeRadius`, `Metric.relRadius`, `Metric.chebyshevRadius`, `Metric.chebRadius`:
  relative and Chebyshev radii in extended (`ℝ≥0∞`) and real (`ℝ`) form, with monotonicity,
  triangle inequality, boundedness finiteness, and `r(C) ≤ diam C ≤ 2 * r(C)`.
- `Metric.IsAdmissible`, `Metric.admissibleHull`:
  admissible subsets and admissible hulls, with closedness, boundedness, normed-space convexity,
  idempotence, relative-radius preservation, and diameter preservation (`ediam`, `diam`).
- `Metric.metricNormalCoeff`, `Metric.IsMetricUniformNormal`, `Metric.banachNormalCoeff`:
  metric and Banach normal structure coefficients, $1/2$ and $1$ bounds, and subtype comparison
  `Metric.metricNormalCoeff_subtype_le_banachNormalCoeff`.
- `Metric.surjective_inclusionInDoubleDual_of_banachNormalCoeff_lt_one`:
  Maluta's reflexivity theorem ($N(E) < 1$ implies reflexivity).
- `Metric.IsHyperconvex`, `Metric.isHyperconvex_iff_forall_type`,
  `Metric.IsHyperconvex.metricNormalCoeff_eq_half`:
  hyperconvex metric spaces and their exact normal coefficient $1/2$.
- `Metric.isHyperconvex_real`, `Metric.isHyperconvex_piLp_top`, `Metric.isHyperconvex_lp_top`,
  `Metric.metricNormalCoeff_real_eq_half`, `Metric.metricNormalCoeff_piLp_top_eq_half`,
  `Metric.metricNormalCoeff_lp_top_eq_half`, `Metric.banachNormalCoeff_lp_top_eq_one`,
  `Metric.discreteBoolMetric`, `Metric.metricNormalCoeff_bool_eq_one`,
  `Metric.not_isMetricUniformNormal_bool`:
  positive hyperconvexity witnesses on $\mathbb{R}$, $\ell^\infty_n$, and $\ell^\infty(\mathbb{N})$,
  separation of `metricNormalCoeff` and `banachNormalCoeff` on $\ell^\infty(\mathbb{N})$, and a
  discrete two-point non-uniformly-normal witness on `Bool`.

## References

* Rafael Espínola, Maria Japón, Daniel Souza, *Orbital Lipschitzian mappings and semigroup
  actions on metric spaces*, arXiv:2306.14303 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Relative and Chebyshev Radii -/

section Radii
variable {X : Type*} [PseudoMetricSpace X]

/-- The extended relative radius `⨆ y ∈ C, edist x y` of a set `C` centered at `x`. -/
noncomputable def relativeRadius (x : X) (C : Set X) : ℝ≥0∞ := ⨆ y ∈ C, edist x y

/-- Definitional unfolding of `Metric.relativeRadius`. -/
theorem relativeRadius_def (x : X) (C : Set X) :
    relativeRadius x C = ⨆ y ∈ C, edist x y := rfl

/-- The real-valued relative radius `(relativeRadius x C).toReal` of a set `C` at `x`. -/
noncomputable def relRadius (x : X) (C : Set X) : ℝ := (relativeRadius x C).toReal

/-- Definitional unfolding of `Metric.relRadius`. -/
theorem relRadius_def (x : X) (C : Set X) : relRadius x C = (relativeRadius x C).toReal := rfl

/-- The extended Chebyshev radius `⨅ x ∈ C, relativeRadius x C` of a set `C`. -/
noncomputable def chebyshevRadius (C : Set X) : ℝ≥0∞ := ⨅ x ∈ C, relativeRadius x C

/-- Definitional unfolding of `Metric.chebyshevRadius`. -/
theorem chebyshevRadius_def (C : Set X) :
    chebyshevRadius C = ⨅ x ∈ C, relativeRadius x C := rfl

/-- The real-valued Chebyshev radius `(chebyshevRadius C).toReal` of a set `C`. -/
noncomputable def chebRadius (C : Set X) : ℝ := (chebyshevRadius C).toReal

/-- Definitional unfolding of `Metric.chebRadius`. -/
theorem chebRadius_def (C : Set X) : chebRadius C = (chebyshevRadius C).toReal := rfl

@[simp, grind =] theorem relativeRadius_empty (x : X) : relativeRadius x ∅ = 0 := by
  simp [relativeRadius]

@[simp, grind =] theorem relRadius_empty (x : X) : relRadius x ∅ = 0 := by simp [relRadius]

@[simp, grind =] theorem relativeRadius_singleton (x y : X) : relativeRadius x {y} = edist x y := by
  simp [relativeRadius]

@[simp, grind =] theorem relRadius_singleton (x y : X) : relRadius x {y} = dist x y := by
  simp [relRadius, dist_edist]

@[simp, grind =] theorem chebyshevRadius_empty : chebyshevRadius (∅ : Set X) = ⊤ := by
  simp [chebyshevRadius]

@[simp, grind =] theorem chebRadius_empty : chebRadius (∅ : Set X) = 0 := by simp [chebRadius]

@[simp, grind =] theorem chebyshevRadius_singleton (x : X) :
    chebyshevRadius ({x} : Set X) = 0 := by simp [chebyshevRadius]

@[simp, grind =] theorem chebRadius_singleton (x : X) : chebRadius ({x} : Set X) = 0 := by
  simp [chebRadius]

@[simp, grind =] theorem relativeRadius_le_iff {x : X} {C : Set X} {r : ℝ≥0∞} :
    relativeRadius x C ≤ r ↔ ∀ y ∈ C, edist x y ≤ r := by simp only [relativeRadius, iSup_le_iff]

/-- Every point `y ∈ C` has `edist x y ≤ relativeRadius x C`. -/
theorem edist_le_relativeRadius {x y : X} {C : Set X} (hy : y ∈ C) :
    edist x y ≤ relativeRadius x C := le_biSup (fun z ↦ edist x z) hy

/-- `relativeRadius x C` is monotone in `C`. -/
@[gcongr] theorem relativeRadius_mono (x : X) {C D : Set X} (h : C ⊆ D) :
    relativeRadius x C ≤ relativeRadius x D := iSup₂_le fun _ hy ↦ edist_le_relativeRadius (h hy)

/-- A bounded set has finite extended relative radius at every point. -/
theorem relativeRadius_lt_top_of_isBounded {C : Set X} (hC : Bornology.IsBounded C) (x : X) :
    relativeRadius x C < ⊤ := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hC
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := r))
  exact relativeRadius_le_iff.mpr fun y hy ↦
    edist_dist x y ▸ ENNReal.ofReal_le_ofReal (Metric.mem_closedBall'.mp (hr hy))

/-- A bounded set does not have infinite extended relative radius at any point. -/
theorem relativeRadius_ne_top_of_isBounded {C : Set X} (hC : Bornology.IsBounded C) (x : X) :
    relativeRadius x C ≠ ⊤ := (relativeRadius_lt_top_of_isBounded hC x).ne

/-- `relRadius` is always nonnegative. -/
theorem relRadius_nonneg {x : X} {C : Set X} : 0 ≤ relRadius x C := ENNReal.toReal_nonneg

/-- On a bounded set `C`, every `y ∈ C` satisfies `dist x y ≤ relRadius x C`. -/
theorem dist_le_relRadius_of_isBounded {C : Set X} (hC : Bornology.IsBounded C) {x y : X}
    (hy : y ∈ C) : dist x y ≤ relRadius x C := by
  rw [dist_edist, relRadius]
  exact ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hC x) (edist_le_relativeRadius hy)

/-- `relRadius x` is monotone on bounded sets. -/
theorem relRadius_mono (x : X) {C D : Set X} (h : C ⊆ D) (hD : Bornology.IsBounded D) :
    relRadius x C ≤ relRadius x D :=
  ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hD x) (relativeRadius_mono x h)

/-- Characterization of `relRadius x C ≤ r` for bounded `C` and `0 ≤ r`. -/
theorem relRadius_le_iff_of_isBounded {C : Set X} (hC : Bornology.IsBounded C) {x : X} {r : ℝ}
    (hr : 0 ≤ r) : relRadius x C ≤ r ↔ ∀ y ∈ C, dist x y ≤ r := by
  refine ⟨fun h y hy ↦ (dist_le_relRadius_of_isBounded hC hy).trans h, fun h ↦ ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hr (relativeRadius_le_iff.mpr fun y hy ↦ ?_)
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h y hy)

/-- Triangle inequality for `relativeRadius`:
`relativeRadius x C ≤ edist x z + relativeRadius z C`. -/
theorem relativeRadius_triangle (x z : X) (C : Set X) :
    relativeRadius x C ≤ edist x z + relativeRadius z C :=
  relativeRadius_le_iff.mpr fun _ hy ↦
    (edist_triangle x z _).trans (add_le_add le_rfl (edist_le_relativeRadius hy))

/-- Triangle inequality for `relRadius` on bounded sets. -/
theorem relRadius_triangle {C : Set X} (hC : Bornology.IsBounded C) (x z : X) :
    relRadius x C ≤ dist x z + relRadius z C := by
  rw [relRadius, dist_edist]
  refine (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨edist_ne_top (x := x) (y := z),
      relativeRadius_ne_top_of_isBounded hC z⟩)
    (relativeRadius_triangle x z C)).trans_eq ?_
  exact ENNReal.toReal_add (edist_ne_top (x := x) (y := z))
    (relativeRadius_ne_top_of_isBounded hC z)

@[simp, grind =] theorem le_chebyshevRadius_iff {C : Set X} {r : ℝ≥0∞} :
    r ≤ chebyshevRadius C ↔ ∀ x ∈ C, r ≤ relativeRadius x C := by
  simp only [chebyshevRadius, le_iInf_iff]

/-- Every `x ∈ C` gives an upper bound `chebyshevRadius C ≤ relativeRadius x C`. -/
theorem chebyshevRadius_le_of_mem {x : X} {C : Set X} (hx : x ∈ C) :
    chebyshevRadius C ≤ relativeRadius x C := biInf_le (fun y ↦ relativeRadius y C) hx

/-- A nonempty bounded set has finite extended Chebyshev radius. -/
theorem chebyshevRadius_lt_top_of_nonempty_of_isBounded {C : Set X} (hC : C.Nonempty)
    (hCb : Bornology.IsBounded C) : chebyshevRadius C < ⊤ :=
  let ⟨x, hx⟩ := hC
  (chebyshevRadius_le_of_mem hx).trans_lt (relativeRadius_lt_top_of_isBounded hCb x)

/-- `chebRadius` is always nonnegative. -/
theorem chebRadius_nonneg {C : Set X} : 0 ≤ chebRadius C := ENNReal.toReal_nonneg

/-- On a bounded set, every `x ∈ C` gives `chebRadius C ≤ relRadius x C`. -/
theorem chebRadius_le_of_mem {C : Set X} (hCb : Bornology.IsBounded C) {x : X} (hx : x ∈ C) :
    chebRadius C ≤ relRadius x C :=
  ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hCb x) (chebyshevRadius_le_of_mem hx)

/-- On any nonempty set `C`, `chebyshevRadius C ≤ Metric.ediam C`. -/
theorem chebyshevRadius_le_ediam {C : Set X} (hC : C.Nonempty) :
    chebyshevRadius C ≤ Metric.ediam C := by
  obtain ⟨x, hx⟩ := hC
  exact (chebyshevRadius_le_of_mem hx).trans
    (relativeRadius_le_iff.mpr fun _ hy ↦ Metric.edist_le_ediam_of_mem hx hy)

/-- On any nonempty set `C`, `Metric.ediam C ≤ 2 * chebyshevRadius C`. -/
theorem ediam_le_two_mul_chebyshevRadius {C : Set X} (_hC : C.Nonempty) :
    Metric.ediam C ≤ 2 * chebyshevRadius C := by
  refine Metric.ediam_le fun y hy z hz ↦ ?_
  have hhalf : edist y z / 2 ≤ chebyshevRadius C := by
    refine le_chebyshevRadius_iff.mpr fun x _ ↦ ENNReal.div_le_of_le_mul' ?_
    calc edist y z ≤ edist y x + edist x z := edist_triangle y x z
      _ = edist x y + edist x z := by rw [edist_comm y x]
      _ ≤ relativeRadius x C + relativeRadius x C :=
        add_le_add (edist_le_relativeRadius hy) (edist_le_relativeRadius hz)
      _ = 2 * relativeRadius x C := (two_mul _).symm
  calc edist y z = 2 * (edist y z / 2) := by
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ 2 * chebyshevRadius C := mul_le_mul_of_nonneg_left hhalf zero_le_two

/-- On a nonempty bounded set `C`, `chebRadius C ≤ Metric.diam C`. -/
theorem chebRadius_le_diam {C : Set X} (hC : C.Nonempty) (hCb : Bornology.IsBounded C) :
    chebRadius C ≤ Metric.diam C :=
  ENNReal.toReal_mono hCb.ediam_ne_top (chebyshevRadius_le_ediam hC)

/-- On a nonempty bounded set `C`, `Metric.diam C ≤ 2 * chebRadius C`. -/
theorem diam_le_two_mul_chebRadius {C : Set X} (hC : C.Nonempty) (hCb : Bornology.IsBounded C) :
    Metric.diam C ≤ 2 * chebRadius C := by
  have hfin := (chebyshevRadius_lt_top_of_nonempty_of_isBounded hC hCb).ne
  rw [Metric.diam, chebRadius, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin)
    (ediam_le_two_mul_chebyshevRadius hC)
end Radii

/-! ### Admissible Sets and Admissible Hulls -/

section Admissible
variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `A : Set X` is *admissible* if it is nonempty and equals the intersection of a
nonempty family of positive-radius closed balls. -/
def IsAdmissible (A : Set X) : Prop :=
  A.Nonempty ∧ ∃ 𝓑 : Set (X × ℝ), 𝓑.Nonempty ∧ (∀ p ∈ 𝓑, 0 < p.2) ∧
    A = ⋂ p ∈ 𝓑, Metric.closedBall p.1 p.2

/-- Definitional unfolding of `Metric.IsAdmissible`. -/
theorem isAdmissible_def (A : Set X) :
    IsAdmissible A = (A.Nonempty ∧ ∃ 𝓑 : Set (X × ℝ), 𝓑.Nonempty ∧ (∀ p ∈ 𝓑, 0 < p.2) ∧
      A = ⋂ p ∈ 𝓑, Metric.closedBall p.1 p.2) := rfl

/-- Characterization of `Metric.IsAdmissible A`. -/
theorem isAdmissible_iff {A : Set X} :
    IsAdmissible A ↔ A.Nonempty ∧ ∃ 𝓑 : Set (X × ℝ), 𝓑.Nonempty ∧ (∀ p ∈ 𝓑, 0 < p.2) ∧
      A = ⋂ p ∈ 𝓑, Metric.closedBall p.1 p.2 := Iff.rfl

/-- Every admissible set is nonempty. -/
theorem IsAdmissible.nonempty {A : Set X} (hA : IsAdmissible A) : A.Nonempty := hA.1

/-- Every admissible set is closed. -/
theorem isClosed_of_isAdmissible {A : Set X} (hA : IsAdmissible A) : IsClosed A := by
  obtain ⟨_, _, _, _, rfl⟩ := hA; exact isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall

/-- Every admissible set is bounded. -/
theorem isBounded_of_isAdmissible {A : Set X} (hA : IsAdmissible A) : Bornology.IsBounded A := by
  obtain ⟨_, _, ⟨_, hp⟩, _, rfl⟩ := hA
  exact Metric.isBounded_closedBall.subset (biInter_subset_of_mem hp)

/-- Every closed ball of positive radius `0 < r` is admissible. -/
theorem isAdmissible_closedBall (x : X) {r : ℝ} (hr : 0 < r) :
    IsAdmissible (Metric.closedBall x r) :=
  ⟨⟨x, Metric.mem_closedBall_self hr.le⟩, {(x, r)}, ⟨(x, r), rfl⟩,
    fun _ hp ↦ by rcases hp with rfl; exact hr, by simp⟩

/-- In a real normed vector space, every admissible set is convex. -/
theorem convex_of_isAdmissible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (hA : IsAdmissible A) : Convex ℝ A := by
  obtain ⟨_, _, _, _, rfl⟩ := hA; exact convex_iInter₂ fun p _ ↦ convex_closedBall p.1 p.2

/-- The *admissible hull* of `C : Set X` is the intersection of all positive-radius closed balls
containing `C`. -/
def admissibleHull (C : Set X) : Set X :=
  ⋂ p ∈ {p : X × ℝ | 0 < p.2 ∧ C ⊆ Metric.closedBall p.1 p.2}, Metric.closedBall p.1 p.2

/-- Definitional unfolding of `Metric.admissibleHull`. -/
theorem admissibleHull_def (C : Set X) :
    admissibleHull C = ⋂ p ∈ {p : X × ℝ | 0 < p.2 ∧ C ⊆ Metric.closedBall p.1 p.2},
      Metric.closedBall p.1 p.2 := rfl

/-- Membership characterization for `Metric.admissibleHull`. -/
@[simp, grind =] theorem mem_admissibleHull_iff {C : Set X} {z : X} :
    z ∈ admissibleHull C ↔
      ∀ (x : X) (r : ℝ), 0 < r → C ⊆ Metric.closedBall x r → z ∈ Metric.closedBall x r := by
  simp only [admissibleHull, mem_iInter, mem_ofPred_eq, and_imp, Prod.forall]

/-- The admissible hull of any set is closed. -/
theorem isClosed_admissibleHull (C : Set X) : IsClosed (admissibleHull C) :=
  isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall

/-- Every set is contained in its admissible hull. -/
theorem subset_admissibleHull (C : Set X) : C ⊆ admissibleHull C := fun _ hz ↦
  mem_admissibleHull_iff.mpr fun _ _ _ hC ↦ hC hz

/-- The admissible hull of a nonempty bounded set is admissible. -/
theorem isAdmissible_admissibleHull {C : Set X} (hC : C.Nonempty)
    (hCb : Bornology.IsBounded C) : IsAdmissible (admissibleHull C) := by
  refine ⟨hC.mono (subset_admissibleHull C),
    {p : X × ℝ | 0 < p.2 ∧ C ⊆ Metric.closedBall p.1 p.2}, ?_, fun _ hp ↦ hp.1, rfl⟩
  obtain ⟨x⟩ := hC; obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hCb
  exact ⟨(x, max R 1), lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-- `admissibleHull` is monotone under set inclusion. -/
@[gcongr] theorem admissibleHull_mono {C D : Set X} (h : C ⊆ D) :
    admissibleHull C ⊆ admissibleHull D := fun _ hz ↦
  mem_admissibleHull_iff.mpr fun x r hr hD ↦ mem_admissibleHull_iff.mp hz x r hr (h.trans hD)

/-- Every admissible set coincides with its admissible hull. -/
theorem IsAdmissible.admissibleHull_eq {A : Set X} (hA : IsAdmissible A) :
    admissibleHull A = A := by
  refine subset_antisymm ?_ (subset_admissibleHull A)
  obtain ⟨_, 𝓑, _, hpos, rfl⟩ := hA; intro z hz
  exact mem_iInter₂.mpr fun p hp ↦
    mem_admissibleHull_iff.mp hz p.1 p.2 (hpos p hp) (biInter_subset_of_mem hp)

/-- `admissibleHull` is idempotent. -/
@[simp] theorem admissibleHull_admissibleHull (C : Set X) :
    admissibleHull (admissibleHull C) = admissibleHull C := by
  refine subset_antisymm ?_ (subset_admissibleHull _)
  intro z hz; refine mem_admissibleHull_iff.mpr fun x r hr hC ↦
    mem_admissibleHull_iff.mp hz x r hr fun w hw ↦ mem_admissibleHull_iff.mp hw x r hr hC

/-- Every point `z ∈ admissibleHull C` satisfies `edist y z ≤ relativeRadius y C`. -/
theorem edist_le_relativeRadius_of_mem_admissibleHull {C : Set X} {y z : X}
    (hz : z ∈ admissibleHull C) : edist y z ≤ relativeRadius y C := by
  by_cases htop : relativeRadius y C = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop, edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have hrpos : 0 < relRadius y C + ε / 2 :=
      add_pos_of_nonneg_of_pos relRadius_nonneg (half_pos hε)
    have hsub : C ⊆ Metric.closedBall y (relRadius y C + ε / 2) := fun w hw ↦ by
      have hle : dist y w ≤ relRadius y C := by
        rw [dist_edist, relRadius]; exact ENNReal.toReal_mono htop (edist_le_relativeRadius hw)
      exact Metric.mem_closedBall'.mpr (hle.trans (lt_add_of_pos_right _ (half_pos hε)).le)
    have hzmem := mem_admissibleHull_iff.mp hz y (relRadius y C + ε / 2) hrpos hsub
    exact (Metric.mem_closedBall'.mp hzmem).trans_lt (by rw [← relRadius_def]; linarith)

/-- On a bounded set `C`, every `z ∈ admissibleHull C` satisfies `dist y z ≤ relRadius y C`. -/
theorem dist_le_relRadius_of_mem_admissibleHull {C : Set X} (hCb : Bornology.IsBounded C)
    {y z : X} (hz : z ∈ admissibleHull C) : dist y z ≤ relRadius y C := by
  rw [dist_edist, relRadius]
  exact ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hCb y)
    (edist_le_relativeRadius_of_mem_admissibleHull hz)

/-- Taking the admissible hull preserves `relativeRadius` at every point. -/
@[simp, grind =] theorem relativeRadius_admissibleHull (x : X) (C : Set X) :
    relativeRadius x (admissibleHull C) = relativeRadius x C :=
  le_antisymm
    (relativeRadius_le_iff.mpr fun _ hz ↦ edist_le_relativeRadius_of_mem_admissibleHull hz)
    (relativeRadius_mono x (subset_admissibleHull C))

/-- The admissible hull has the same extended diameter as the original set. -/
@[simp, grind =] theorem ediam_admissibleHull (C : Set X) :
    Metric.ediam (admissibleHull C) = Metric.ediam C := by
  refine le_antisymm ?_ (Metric.ediam_mono (subset_admissibleHull C))
  refine Metric.ediam_le fun y hy z hz ↦ (edist_le_relativeRadius_of_mem_admissibleHull hz).trans ?_
  refine relativeRadius_le_iff.mpr fun w hw ↦ ?_
  rw [edist_comm]
  exact (edist_le_relativeRadius_of_mem_admissibleHull hy).trans
    (relativeRadius_le_iff.mpr fun _ hu ↦ Metric.edist_le_ediam_of_mem hw hu)

/-- The admissible hull has the same real diameter as the original set. -/
@[simp, grind =] theorem diam_admissibleHull (C : Set X) :
    Metric.diam (admissibleHull C) = Metric.diam C := by
  simp only [Metric.diam, ediam_admissibleHull]

/-- A set is bounded if and only if its admissible hull is bounded. -/
@[simp, grind =] theorem isBounded_admissibleHull_iff (C : Set X) :
    Bornology.IsBounded (admissibleHull C) ↔ Bornology.IsBounded C := by
  simp only [Metric.isBounded_iff_ediam_ne_top, ediam_admissibleHull]

/-- Taking the admissible hull does not increase the extended Chebyshev radius. -/
theorem chebyshevRadius_admissibleHull_le (C : Set X) :
    chebyshevRadius (admissibleHull C) ≤ chebyshevRadius C := by
  refine le_chebyshevRadius_iff.mpr fun x hx ↦ ?_
  rw [← relativeRadius_admissibleHull x C]
  exact chebyshevRadius_le_of_mem (subset_admissibleHull C hx)

/-- In a metric space, the admissible hull of a singleton `{x}` is `{x}`. -/
@[simp, grind =] theorem admissibleHull_singleton {Y : Type*} [MetricSpace Y] (x : Y) :
    admissibleHull ({x} : Set Y) = {x} := by
  refine subset_antisymm (fun z hz ↦ ?_) (subset_admissibleHull {x})
  have hle : edist x z ≤ 0 := by
    simpa only [relativeRadius_singleton, edist_self] using
      edist_le_relativeRadius_of_mem_admissibleHull (y := x) hz
  exact Set.mem_singleton_iff.mpr (eq_of_edist_eq_zero (le_antisymm hle zero_le)).symm
end Admissible

/-! ### Normal Structure Coefficients and Maluta's Reflexivity Theorem -/

section NormalCoeff

/-- The *metric normal coefficient* of a metric space `X`, defined as the supremum of
`chebRadius A / Metric.diam A` over all admissible sets `A : Set X` of positive diameter. -/
noncomputable def metricNormalCoeff (X : Type*) [MetricSpace X] : ℝ :=
  sSup {r : ℝ | ∃ A : Set X, IsAdmissible A ∧ 0 < Metric.diam A ∧
    r = chebRadius A / Metric.diam A}

/-- Definitional unfolding of `Metric.metricNormalCoeff`. -/
theorem metricNormalCoeff_def (X : Type*) [MetricSpace X] :
    metricNormalCoeff X = sSup {r : ℝ | ∃ A : Set X, IsAdmissible A ∧ 0 < Metric.diam A ∧
      r = chebRadius A / Metric.diam A} := rfl

/-- A metric space `X` has *uniform metric normal structure* if `metricNormalCoeff X < 1`. -/
def IsMetricUniformNormal (X : Type*) [MetricSpace X] : Prop := metricNormalCoeff X < 1

/-- Definitional unfolding of `Metric.IsMetricUniformNormal`. -/
theorem isMetricUniformNormal_def (X : Type*) [MetricSpace X] :
    IsMetricUniformNormal X = (metricNormalCoeff X < 1) := rfl

/-- Characterization of `Metric.IsMetricUniformNormal`. -/
@[simp, grind =] theorem isMetricUniformNormal_iff (X : Type*) [MetricSpace X] :
    IsMetricUniformNormal X ↔ metricNormalCoeff X < 1 := Iff.rfl

private theorem metricNormalCoeff_set_bddAbove (X : Type*) [MetricSpace X] :
    BddAbove {r : ℝ | ∃ A : Set X, IsAdmissible A ∧ 0 < Metric.diam A ∧
      r = chebRadius A / Metric.diam A} := by
  refine ⟨1, ?_⟩; rintro r ⟨A, hA, hdiam, rfl⟩
  exact (div_le_one hdiam).mpr (chebRadius_le_diam hA.nonempty (isBounded_of_isAdmissible hA))

/-- On any subsingleton metric space, `metricNormalCoeff X = 0`. -/
theorem metricNormalCoeff_eq_zero_of_subsingleton (X : Type*) [MetricSpace X] [Subsingleton X] :
    metricNormalCoeff X = 0 := by
  have hempty : {r : ℝ | ∃ A : Set X, IsAdmissible A ∧ 0 < Metric.diam A ∧
      r = chebRadius A / Metric.diam A} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A _ hdiam _
    rw [Metric.diam_subsingleton Set.subsingleton_of_subsingleton] at hdiam; exact lt_irrefl 0 hdiam
  rw [metricNormalCoeff, hempty, Real.sSup_empty]

/-- Every subsingleton metric space has uniform metric normal structure. -/
theorem isMetricUniformNormal_of_subsingleton (X : Type*) [MetricSpace X] [Subsingleton X] :
    IsMetricUniformNormal X := by
  rw [isMetricUniformNormal_iff, metricNormalCoeff_eq_zero_of_subsingleton]; exact zero_lt_one

/-- On any nontrivial metric space `X`, `1 / 2 ≤ metricNormalCoeff X`. -/
theorem half_le_metricNormalCoeff (X : Type*) [MetricSpace X] [Nontrivial X] :
    (1 / 2 : ℝ) ≤ metricNormalCoeff X := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let A : Set X := admissibleHull {x, y}
  have hAdm : IsAdmissible A := isAdmissible_admissibleHull ⟨x, Set.mem_insert x {y}⟩
    ((Set.finite_singleton y).insert x).isBounded
  have hdiam : 0 < Metric.diam A := by
    rw [show A = admissibleHull {x, y} from rfl, diam_admissibleHull, Metric.diam_pair]
    exact dist_pos.mpr hxy
  have hhalf : (1 / 2 : ℝ) ≤ chebRadius A / Metric.diam A := by
    rw [le_div_iff₀ hdiam]
    linarith [diam_le_two_mul_chebRadius hAdm.nonempty (isBounded_of_isAdmissible hAdm)]
  exact hhalf.trans (le_csSup (metricNormalCoeff_set_bddAbove X) ⟨A, hAdm, hdiam, rfl⟩)

/-- For every metric space `X`, `metricNormalCoeff X ≤ 1`. -/
theorem metricNormalCoeff_le_one (X : Type*) [MetricSpace X] : metricNormalCoeff X ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one; rintro r ⟨A, hA, hdiam, rfl⟩
  exact (div_le_one hdiam).mpr (chebRadius_le_diam hA.nonempty (isBounded_of_isAdmissible hA))

/-- For every metric space `X`, `0 ≤ metricNormalCoeff X`. -/
theorem metricNormalCoeff_nonneg (X : Type*) [MetricSpace X] : 0 ≤ metricNormalCoeff X := by
  rcases subsingleton_or_nontrivial X with _ | _
  · rw [metricNormalCoeff_eq_zero_of_subsingleton]
  · exact le_trans (by norm_num) (half_le_metricNormalCoeff X)

/-- Every admissible set `A : Set X` satisfies `chebRadius A ≤ metricNormalCoeff X * Metric.diam A`.
-/
theorem chebRadius_le_metricNormalCoeff_mul_diam {X : Type*} [MetricSpace X] {A : Set X}
    (hA : IsAdmissible A) : chebRadius A ≤ metricNormalCoeff X * Metric.diam A := by
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := A)) with hzero | hpos
  · have hle : chebRadius A ≤ 0 :=
      hzero ▸ chebRadius_le_diam hA.nonempty (isBounded_of_isAdmissible hA)
    rw [le_antisymm hle chebRadius_nonneg, ← hzero, mul_zero]
  · exact (div_le_iff₀ hpos).mp (le_csSup (metricNormalCoeff_set_bddAbove X) ⟨A, hA, hpos, rfl⟩)

section Banach

/-- The *Banach normal structure coefficient* of a real normed space `E`, defined as the supremum
of `chebRadius C / Metric.diam C` over all nonempty closed bounded convex subsets `C : Set E` of
positive diameter. -/
noncomputable def banachNormalCoeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  sSup {r : ℝ | ∃ C : Set E, C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
    Bornology.IsBounded C ∧ 0 < Metric.diam C ∧ r = chebRadius C / Metric.diam C}

/-- Definitional unfolding of `Metric.banachNormalCoeff`. -/
theorem banachNormalCoeff_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    banachNormalCoeff E = sSup {r : ℝ | ∃ C : Set E, C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      Bornology.IsBounded C ∧ 0 < Metric.diam C ∧ r = chebRadius C / Metric.diam C} := rfl

private theorem banachNormalCoeff_set_bddAbove (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    BddAbove {r : ℝ | ∃ C : Set E, C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      Bornology.IsBounded C ∧ 0 < Metric.diam C ∧ r = chebRadius C / Metric.diam C} := by
  refine ⟨1, ?_⟩; rintro r ⟨C, hne, _, _, hbd, hdiam, rfl⟩
  exact (div_le_one hdiam).mpr (chebRadius_le_diam hne hbd)

/-- On any nontrivial real normed space `E`, `1 / 2 ≤ banachNormalCoeff E`. -/
theorem half_le_banachNormalCoeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (1 / 2 : ℝ) ≤ banachNormalCoeff E := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let C : Set E := Metric.closedBall 0 1
  have hCne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hCbd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have hdiam : 0 < Metric.diam C := by
    have hd : 1 ≤ dist u 0 := by simp [hu_norm]
    exact zero_lt_one.trans_le (hd.trans (Metric.dist_le_diam_of_mem hCbd
      (by simp [C, hu_norm]) (Metric.mem_closedBall_self zero_le_one)))
  have hhalf : (1 / 2 : ℝ) ≤ chebRadius C / Metric.diam C := by
    rw [le_div_iff₀ hdiam]; linarith [diam_le_two_mul_chebRadius hCne hCbd]
  exact hhalf.trans (le_csSup (banachNormalCoeff_set_bddAbove E)
    ⟨C, hCne, Metric.isClosed_closedBall, convex_closedBall 0 1, hCbd, hdiam, rfl⟩)

/-- For every real normed space `E`, `banachNormalCoeff E ≤ 1`. -/
theorem banachNormalCoeff_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    banachNormalCoeff E ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one; rintro r ⟨C, hne, _, _, hbd, hdiam, rfl⟩
  exact (div_le_one hdiam).mpr (chebRadius_le_diam hne hbd)

/-- For every real normed space `E`, `0 ≤ banachNormalCoeff E`. -/
theorem banachNormalCoeff_nonneg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    0 ≤ banachNormalCoeff E := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine le_of_eq ?_
    have hempty : {r : ℝ | ∃ C : Set E, C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
        Bornology.IsBounded C ∧ 0 < Metric.diam C ∧ r = chebRadius C / Metric.diam C} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro C _ _ _ _ hdiam _
      rw [Metric.diam_subsingleton Set.subsingleton_of_subsingleton] at hdiam
      exact lt_irrefl 0 hdiam
    rw [banachNormalCoeff, hempty, Real.sSup_empty]
  · exact le_trans (by norm_num) (half_le_banachNormalCoeff E)

/-- Every nonempty closed bounded convex subset `C : Set E` satisfies
`chebRadius C ≤ banachNormalCoeff E * Metric.diam C`. -/
theorem chebRadius_le_banachNormalCoeff_mul_diam {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcvx : Convex ℝ C)
    (hCbd : Bornology.IsBounded C) : chebRadius C ≤ banachNormalCoeff E * Metric.diam C := by
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := C)) with hzero | hpos
  · have hle : chebRadius C ≤ 0 := hzero ▸ chebRadius_le_diam hCne hCbd
    rw [le_antisymm hle chebRadius_nonneg, ← hzero, mul_zero]
  · exact (div_le_iff₀ hpos).mp (le_csSup (banachNormalCoeff_set_bddAbove E)
      ⟨C, hCne, hCcl, hCcvx, hCbd, hpos, rfl⟩)

/-- For any closed convex subset `C : Set E` (in particular, any nonempty closed convex subset), the
metric normal coefficient of the subtype `C` is at most `banachNormalCoeff E`. -/
theorem metricNormalCoeff_subtype_le_banachNormalCoeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : Set E) (hCcl : IsClosed C) (hCcvx : Convex ℝ C) :
    metricNormalCoeff C ≤ banachNormalCoeff E := by
  refine Real.sSup_le ?_ (banachNormalCoeff_nonneg E)
  rintro r ⟨A, hA, hdiam, rfl⟩
  let A' : Set E := Subtype.val '' A
  have hAne : A'.Nonempty := hA.nonempty.image Subtype.val
  have hAcl : IsClosed A' :=
    hCcl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (isClosed_of_isAdmissible hA)
  have hiso : Isometry (Subtype.val : C → E) := fun _ _ ↦ rfl
  have hAbd : Bornology.IsBounded A' := (Metric.isBounded_iff_ediam_ne_top).mpr (by
    rw [hiso.ediam_image A]; exact (isBounded_of_isAdmissible hA).ediam_ne_top)
  have hdiam_eq : Metric.diam A' = Metric.diam A := hiso.diam_image A
  have hAcvx : Convex ℝ A' := by
    obtain ⟨_, 𝓑, _, _, hAeq⟩ := hA
    have hA'_eq : A' = C ∩ ⋂ p ∈ 𝓑, Metric.closedBall p.1.val p.2 := by
      ext z
      simp only [A', Set.mem_image, Subtype.exists, Set.mem_inter_iff, Set.mem_iInter,
        Metric.mem_closedBall, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨hzC, hz⟩ ↦ ⟨hzC, fun p hp ↦ ?_⟩, fun ⟨hzC, hz⟩ ↦ ⟨hzC, ?_⟩⟩
      · have hmem : (⟨z, hzC⟩ : C) ∈ A := hz
        rw [hAeq] at hmem; exact Metric.mem_closedBall.mp (Set.mem_iInter₂.mp hmem p hp)
      · rw [hAeq]; exact Set.mem_iInter₂.mpr fun p hp ↦ Metric.mem_closedBall.mpr (hz p hp)
    rw [hA'_eq]; exact hCcvx.inter (convex_iInter₂ fun p _ ↦ convex_closedBall p.1.val p.2)
  have hcheb_eq : chebRadius A = chebRadius A' := by
    have hrel : ∀ x : C, relativeRadius x A = relativeRadius x.val A' := fun x ↦ by
      simp only [relativeRadius_def, A', iSup_image]; rfl
    have hcheb : chebyshevRadius A = chebyshevRadius A' := by
      simp only [chebyshevRadius_def, A', iInf_image]
      exact iInf_congr fun x ↦ iInf_congr fun _ ↦ hrel x
    simp only [chebRadius_def, hcheb]
  rw [hcheb_eq, ← hdiam_eq]
  exact le_csSup (banachNormalCoeff_set_bddAbove E)
    ⟨A', hAne, hAcl, hAcvx, hAbd, hdiam_eq ▸ hdiam, rfl⟩
end Banach
end NormalCoeff

/-! ### Maluta's Reflexivity Theorem -/

section Maluta

private lemma convex_setOf_dual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : StrongDual ℝ E) (c : ℝ) : Convex ℝ {u : E | g u = c} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]

private lemma diam_convexHull_closure_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {D : ℝ} (hD : 0 ≤ D) (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ x ∈ closure (convexHull ℝ S), ∀ y ∈ closure (convexHull ℝ S), dist x y ≤ D := by
  have hdiamC : Metric.ediam (closure (convexHull ℝ S)) ≤ ENNReal.ofReal D := by
    rw [Metric.ediam_closure, convexHull_ediam]
    exact Metric.ediam_le_of_forall_dist_le hS
  intro x hx y hy; rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal hD ((Metric.edist_le_ediam_of_mem hx hy).trans hdiamC)

private lemma dist_triangular_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : 0 < θ) {y : ℕ → E} {g : ℕ → StrongDual ℝ E}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hdiag : ∀ i j, i ≤ j → g i (y j) = θ)
    (hzero : ∀ i j, j < i → g i (y j) = 0) (k : ℕ) : θ ≤ dist (y (k + 1)) (y k) := by
  have heval : g (k + 1) (y (k + 1) - y k) = θ := by
    rw [map_sub, hdiag (k + 1) (k + 1) le_rfl, hzero (k + 1) k (Nat.lt_succ_self k), sub_zero]
  have hle := (g (k + 1)).le_opNorm (y (k + 1) - y k)
  rw [heval, Real.norm_eq_abs, abs_of_pos hθ] at hle
  calc θ ≤ ‖g (k + 1)‖ * ‖y (k + 1) - y k‖ := hle
    _ ≤ 1 * ‖y (k + 1) - y k‖ := mul_le_mul_of_nonneg_right (hg (k + 1)) (norm_nonneg _)
    _ = dist (y (k + 1)) (y k) := by rw [one_mul, dist_eq_norm]

private theorem maluta_shrink_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N α θ D : ℝ} (hN : banachNormalCoeff E ≤ N) (hNα : N < α) (hθ : 0 < θ) (hD : θ ≤ D)
    (y : ℕ → E) (g : ℕ → StrongDual ℝ E) (hg_norm : ∀ k, ‖g k‖ ≤ 1)
    (hdiag : ∀ i j, i ≤ j → g i (y j) = θ) (hzero : ∀ i j, j < i → g i (y j) = 0)
    (hdiam : ∀ i j, dist (y i) (y j) ≤ D) :
    ∃ (y' : ℕ → E) (g' : ℕ → StrongDual ℝ E),
      (∀ k, ‖g' k‖ ≤ 1) ∧ (∀ i j, i ≤ j → g' i (y' j) = θ) ∧
      (∀ i j, j < i → g' i (y' j) = 0) ∧ (∀ i j, dist (y' i) (y' j) ≤ α * D) := by
  classical
  have hDpos : 0 < D := lt_of_lt_of_le hθ hD
  have hαpos : 0 < α := lt_of_le_of_lt ((banachNormalCoeff_nonneg E).trans hN) hNα
  have hstep : ∀ k : ℕ, ∃ m : ℕ, ∃ z' : E, k ≤ m ∧ z' ∈ convexHull ℝ (y '' Icc k m) ∧
      ∀ w ∈ convexHull ℝ (y '' Ici k), dist z' w ≤ α * D := by
    intro k; let S : Set E := y '' Ici k; let T : Set E := closure (convexHull ℝ S)
    have hTne : T.Nonempty :=
      ⟨y k, subset_closure (subset_convexHull ℝ S ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩)⟩
    have hTdist : ∀ u ∈ T, ∀ v ∈ T, dist u v ≤ D :=
      diam_convexHull_closure_le hDpos.le (by rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩; exact hdiam i j)
    have hTbd : Bornology.IsBounded T := (Metric.isBounded_iff_ediam_ne_top).mpr
      ((Metric.ediam_le_of_forall_dist_le hTdist).trans_lt ENNReal.ofReal_lt_top).ne
    have hTdiam_le : Metric.diam T ≤ D := Metric.diam_le_of_forall_dist_le hDpos.le hTdist
    have hTdiam_pos : 0 < Metric.diam T := by
      have hle : dist (y (k + 1)) (y k) ≤ Metric.diam T := Metric.dist_le_diam_of_mem hTbd
        (subset_closure (subset_convexHull ℝ S ⟨k + 1, Set.mem_Ici.mpr (Nat.le_succ k), rfl⟩))
        (subset_closure (subset_convexHull ℝ S ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩))
      exact hθ.trans_le ((dist_triangular_ge hθ hg_norm hdiag hzero k).trans hle)
    have hcheb_lt : chebRadius T < α * D := by
      have h1 := chebRadius_le_banachNormalCoeff_mul_diam hTne isClosed_closure
        (convex_convexHull ℝ S).closure hTbd
      have h2 := mul_le_mul_of_nonneg_right hN (Metric.diam_nonneg (s := T))
      have h3 := mul_lt_mul_of_pos_right hNα hTdiam_pos
      have h4 := mul_le_mul_of_nonneg_left hTdiam_le hαpos.le; linarith
    let ε : ℝ := (α * D - chebRadius T) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcheb_lt' : chebyshevRadius T < ENNReal.ofReal (chebRadius T + ε) := by
      rw [← ENNReal.ofReal_toReal (chebyshevRadius_lt_top_of_nonempty_of_isBounded hTne hTbd).ne,
        ← chebRadius_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [chebRadius_nonneg (C := T)])).mpr
        (by linarith)
    obtain ⟨z, hzT, hz_rel⟩ :
        ∃ z ∈ T, relativeRadius z T < ENNReal.ofReal (chebRadius T + ε) := by
      by_contra hno; push Not at hno; exact not_lt_of_ge (le_chebyshevRadius_iff.mpr hno) hcheb_lt'
    have hδ : 0 < α * D - (chebRadius T + ε) := by dsimp [ε]; linarith
    obtain ⟨z', hz'C, hz'dist⟩ := Metric.mem_closure_iff.mp hzT _ hδ
    have hz'_rel : relativeRadius z' T ≤ ENNReal.ofReal (α * D) := by
      have hadd : (α * D - (chebRadius T + ε)) + (chebRadius T + ε) = α * D := by ring
      calc relativeRadius z' T ≤ edist z' z + relativeRadius z T := relativeRadius_triangle z' z T
        _ ≤ ENNReal.ofReal (α * D - (chebRadius T + ε)) + ENNReal.ofReal (chebRadius T + ε) := by
          refine add_le_add ?_ hz_rel.le
          rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hz'dist.le
        _ = ENNReal.ofReal (α * D) := by
          rw [← ENNReal.ofReal_add hδ.le (by linarith [chebRadius_nonneg (C := T)]), hadd]
    rw [convexHull_eq_union] at hz'C; simp only [Set.mem_iUnion, exists_prop] at hz'C
    obtain ⟨t, hts, _, hzt⟩ := hz'C
    have hidx : ∀ e : t, ∃ i : ℕ, k ≤ i ∧ y i = e.val := fun e ↦ hts e.property
    let idx : t → ℕ := fun e ↦ (hidx e).choose; let m : ℕ := max k (Finset.univ.sup idx)
    have htm : (t : Set E) ⊆ y '' Icc k m := fun e he ↦
      ⟨idx ⟨e, he⟩, ⟨(hidx ⟨e, he⟩).choose_spec.1,
        (Finset.le_sup (Finset.mem_univ (⟨e, he⟩ : t))).trans (le_max_right _ _)⟩,
        (hidx ⟨e, he⟩).choose_spec.2⟩
    refine ⟨m, z', le_max_left _ _, convexHull_mono htm hzt, fun w hw ↦ ?_⟩
    rw [dist_edist]; exact ENNReal.toReal_le_of_le_ofReal (mul_pos hαpos hDpos).le
      ((edist_le_relativeRadius (subset_closure hw)).trans hz'_rel)
  let stepFn : (k : ℕ) → Σ' m : ℕ, { z : E // k ≤ m ∧
      z ∈ convexHull ℝ (y '' Icc k m) ∧ ∀ w ∈ convexHull ℝ (y '' Ici k), dist z w ≤ α * D } :=
    fun k ↦ ⟨(hstep k).choose, (hstep k).choose_spec.choose, (hstep k).choose_spec.choose_spec⟩
  let kseq : ℕ → ℕ := Nat.rec 0 fun _ kn ↦ (stepFn kn).1 + 1
  have hk_strict : StrictMono kseq :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_of_le (stepFn (kseq n)).2.property.1
  let y' : ℕ → E := fun n ↦ (stepFn (kseq n)).2.val
  refine ⟨y', fun n ↦ g (kseq n), fun n ↦ hg_norm (kseq n), ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : y '' Icc (kseq j) (stepFn (kseq j)).1 ⊆ {u : E | g (kseq i) u = θ} := by
      rintro _ ⟨t, ⟨ht₁, _⟩, rfl⟩; exact hdiag (kseq i) t ((hk_strict.monotone hij).trans ht₁)
    exact convexHull_min hsub (convex_setOf_dual_eq (g (kseq i)) θ) (stepFn (kseq j)).2.property.2.1
  · intro i j hji
    have hkj : (stepFn (kseq j)).1 < kseq i :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (hk_strict.monotone hji)
    have hsub : y '' Icc (kseq j) (stepFn (kseq j)).1 ⊆ {u : E | g (kseq i) u = 0} := by
      rintro _ ⟨t, ⟨_, ht₂⟩, rfl⟩; exact hzero (kseq i) t (lt_of_le_of_lt ht₂ hkj)
    exact convexHull_min hsub (convex_setOf_dual_eq (g (kseq i)) 0) (stepFn (kseq j)).2.property.2.1
  · intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hsub : Icc (kseq j) (stepFn (kseq j)).1 ⊆ Ici (kseq i) :=
        fun _ ⟨ht₁, _⟩ ↦ (hk_strict.monotone hij.le).trans ht₁
      exact (stepFn (kseq i)).2.property.2.2 (y' j)
        (convexHull_mono (Set.image_mono hsub) (stepFn (kseq j)).2.property.2.1)
    · simpa only [dist_self] using (mul_pos hαpos hDpos).le
    · rw [dist_comm]
      have hsub : Icc (kseq i) (stepFn (kseq i)).1 ⊆ Ici (kseq j) :=
        fun _ ⟨ht₁, _⟩ ↦ (hk_strict.monotone hij.le).trans ht₁
      exact (stepFn (kseq j)).2.property.2.2 (y' i)
        (convexHull_mono (Set.image_mono hsub) (stepFn (kseq i)).2.property.2.1)

/-- **Maluta's Reflexivity Theorem**: every real Banach space `E` with `banachNormalCoeff E < 1`
is reflexive, i.e., `NormedSpace.inclusionInDoubleDual ℝ E` is surjective. -/
theorem surjective_inclusionInDoubleDual_of_banachNormalCoeff_lt_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hE : banachNormalCoeff E < 1) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  by_contra hnsurj
  obtain ⟨θ, x, f, hθ, hx_norm, hf_norm, hdiag, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hnsurj
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    have hev := hdiag 0 0 le_rfl; rw [h0, map_zero] at hev; exact hθ.ne hev
  have : Nontrivial E := ⟨⟨x 0, 0, hx0_ne⟩⟩
  let N := banachNormalCoeff E; let α := (N + 1) / 2
  have hN_half : (1 / 2 : ℝ) ≤ N := half_le_banachNormalCoeff E
  have hNα : N < α := by dsimp [α, N]; linarith
  have hα_lt : α < 1 := by dsimp [α, N]; linarith
  have hiter : ∀ n : ℕ, ∃ (y : ℕ → E) (g : ℕ → StrongDual ℝ E),
      (∀ k, ‖g k‖ ≤ 1) ∧ (∀ i j, i ≤ j → g i (y j) = θ) ∧
      (∀ i j, j < i → g i (y j) = 0) ∧ (∀ i j, dist (y i) (y j) ≤ α ^ n * 2) := by
    intro n; induction n with
    | zero => exact ⟨x, f, hf_norm, hdiag, hzero, fun i j ↦
        (dist_le_norm_add_norm (x i) (x j)).trans (by linarith [hx_norm i, hx_norm j])⟩
    | succ n ih =>
      obtain ⟨y, g, hgn, hdg, hz, hd⟩ := ih
      have hD : θ ≤ α ^ n * 2 := (dist_triangular_ge hθ hgn hdg hz 0).trans (hd 1 0)
      obtain ⟨y', g', hgn', hdg', hz', hd'⟩ :=
        maluta_shrink_step (le_refl N) hNα hθ hD y g hgn hdg hz hd
      exact ⟨y', g', hgn', hdg', hz', fun i j ↦ (hd' i j).trans_eq (by ring)⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hθ zero_lt_two) hα_lt
  obtain ⟨y, g, hgn, hdg, hz, hd⟩ := hiter M
  have hθ_le := dist_triangular_ge hθ hgn hdg hz 0
  have hM2 : α ^ M * 2 < θ := (lt_div_iff₀ zero_lt_two).mp hM; linarith [hd 1 0]

end Maluta

/-! ### Hyperconvex Metric Spaces -/

section Hyperconvex
universe u v

/-- A metric space `X` is *hyperconvex* if every pairwise-intersecting family of closed balls
`S : Set (X × ℝ)` (meaning `0 ≤ p.2` and `dist p.1 q.1 ≤ p.2 + q.2` for all `p, q ∈ S`) has
nonempty total intersection. -/
def IsHyperconvex (X : Type*) [MetricSpace X] : Prop :=
  ∀ S : Set (X × ℝ), (∀ p ∈ S, 0 ≤ p.2) →
    (∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ p.2 + q.2) →
    (⋂ p ∈ S, Metric.closedBall p.1 p.2).Nonempty

/-- Definitional unfolding of `Metric.IsHyperconvex`. -/
theorem isHyperconvex_def (X : Type*) [MetricSpace X] :
    IsHyperconvex X = (∀ S : Set (X × ℝ), (∀ p ∈ S, 0 ≤ p.2) →
      (∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ p.2 + q.2) →
      (⋂ p ∈ S, Metric.closedBall p.1 p.2).Nonempty) := rfl

/-- Indexed-family characterization of hyperconvexity across any index type in the same universe.
-/
theorem isHyperconvex_iff_forall_type {X : Type u} [MetricSpace X] :
    IsHyperconvex X ↔ ∀ (ι : Type u) (c : ι → X) (r : ι → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i j, dist (c i) (c j) ≤ r i + r j) →
      (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := by
  refine ⟨fun hX ι c r hr hdist ↦ ?_, fun h S hr hdist ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hX (Set.range fun i ↦ (c i, r i)) (by rintro _ ⟨i, rfl⟩; exact hr i)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hdist i j)
    exact ⟨z, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hz (c i, r i) ⟨i, rfl⟩⟩
  · obtain ⟨z, hz⟩ := h S (fun p ↦ p.val.1) (fun p ↦ p.val.2)
      (fun p ↦ hr p.val p.property) (fun p q ↦ hdist p.val p.property q.val q.property)
    exact ⟨z, Set.mem_iInter₂.mpr fun p hp ↦ Set.mem_iInter.mp hz ⟨p, hp⟩⟩

/-- Every hyperconvex space satisfies the closed-ball intersection property for indexed families in
any universe. -/
theorem IsHyperconvex.nonempty_iInter_closedBall {X : Type u} [MetricSpace X]
    (hX : IsHyperconvex X) {ι : Type v} (c : ι → X) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hdist : ∀ i j, dist (c i) (c j) ≤ r i + r j) :
    (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := by
  obtain ⟨z, hz⟩ := hX (Set.range fun i ↦ (c i, r i)) (by rintro _ ⟨i, rfl⟩; exact hr i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hdist i j)
  exact ⟨z, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hz (c i, r i) ⟨i, rfl⟩⟩

/-- Every hyperconvex metric space is nonempty (by taking the empty family of closed balls). -/
theorem IsHyperconvex.nonempty {X : Type*} [MetricSpace X] (hX : IsHyperconvex X) : Nonempty X :=
  let ⟨z, _⟩ := hX ∅ (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h); ⟨z⟩

/-- In a hyperconvex metric space, every admissible set `A` has `chebRadius A ≤ diam A / 2`. -/
theorem IsHyperconvex.chebRadius_le_half_diam {X : Type*} [MetricSpace X] (hX : IsHyperconvex X)
    {A : Set X} (hA : IsAdmissible A) : chebRadius A ≤ (1 / 2 : ℝ) * Metric.diam A := by
  have hAbd := isBounded_of_isAdmissible hA
  obtain ⟨⟨a₀, ha₀⟩, 𝓑, _, h𝓑pos, hAeq⟩ := hA
  let d := Metric.diam A
  let S : Set (X × ℝ) := 𝓑 ∪ (fun a ↦ (a, d / 2)) '' A
  have hSpos : ∀ p ∈ S, 0 ≤ p.2 := by
    rintro p (hp | ⟨_, _, rfl⟩)
    · exact (h𝓑pos p hp).le
    · exact div_nonneg Metric.diam_nonneg zero_le_two
  have hSdist : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ p.2 + q.2 := by
    rintro p (hp | ⟨a, ha, rfl⟩) q (hq | ⟨b, hb, rfl⟩)
    · have ha₀p : a₀ ∈ Metric.closedBall p.1 p.2 := by
        have h := ha₀; rw [hAeq] at h; exact Set.mem_iInter₂.mp h p hp
      have ha₀q : a₀ ∈ Metric.closedBall q.1 q.2 := by
        have h := ha₀; rw [hAeq] at h; exact Set.mem_iInter₂.mp h q hq
      exact (dist_triangle p.1 a₀ q.1).trans
        (add_le_add (Metric.mem_closedBall'.mp ha₀p) (Metric.mem_closedBall.mp ha₀q))
    · have hbp : b ∈ Metric.closedBall p.1 p.2 := by
        have h := hb; rw [hAeq] at h; exact Set.mem_iInter₂.mp h p hp
      exact (Metric.mem_closedBall'.mp hbp).trans
        (le_add_of_nonneg_right (div_nonneg Metric.diam_nonneg zero_le_two))
    · have haq : a ∈ Metric.closedBall q.1 q.2 := by
        have h := ha; rw [hAeq] at h; exact Set.mem_iInter₂.mp h q hq
      exact (Metric.mem_closedBall.mp haq).trans
        (le_add_of_nonneg_left (div_nonneg Metric.diam_nonneg zero_le_two))
    · calc dist a b ≤ d := Metric.dist_le_diam_of_mem hAbd ha hb
        _ = d / 2 + d / 2 := (add_halves d).symm
  obtain ⟨z, hz⟩ := hX S hSpos hSdist
  have hzA : z ∈ A := by
    rw [hAeq]
    exact Set.mem_iInter₂.mpr fun p hp ↦ Set.mem_iInter₂.mp hz p (Set.mem_union_left _ hp)
  have hz_rel : relRadius z A ≤ d / 2 :=
    (relRadius_le_iff_of_isBounded hAbd (div_nonneg Metric.diam_nonneg zero_le_two)).mpr
      fun a ha ↦ Metric.mem_closedBall.mp
        (Set.mem_iInter₂.mp hz (a, d / 2) (Set.mem_union_right _ ⟨a, ha, rfl⟩))
  exact (chebRadius_le_of_mem hAbd hzA).trans (hz_rel.trans_eq (by ring))

/-- Every nontrivial hyperconvex metric space has metric normal coefficient equal to `1 / 2`. -/
theorem IsHyperconvex.metricNormalCoeff_eq_half {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsHyperconvex X) : metricNormalCoeff X = 1 / 2 := by
  refine le_antisymm (Real.sSup_le ?_ (by norm_num)) (half_le_metricNormalCoeff X)
  rintro r ⟨A, hA, hdiam, rfl⟩
  exact (div_le_iff₀ hdiam).mpr (by linarith [hX.chebRadius_le_half_diam hA])

/-- Every hyperconvex metric space has uniform metric normal structure. -/
theorem IsHyperconvex.isMetricUniformNormal {X : Type*} [MetricSpace X] (hX : IsHyperconvex X) :
    IsMetricUniformNormal X := by
  rw [isMetricUniformNormal_iff]
  rcases subsingleton_or_nontrivial X with _ | _
  · rw [metricNormalCoeff_eq_zero_of_subsingleton]; exact zero_lt_one
  · rw [hX.metricNormalCoeff_eq_half]; norm_num
end Hyperconvex

/-! ### Positive and Negative Witnesses -/

section Witnesses

private theorem real_iInter_closedBall_nonempty_of_pair {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ p.2 + q.2) :
    (⋂ p ∈ S, Metric.closedBall p.1 p.2).Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, by simp⟩
  · let A : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 - p.2) '' S
    have hle : ∀ p ∈ S, ∀ q ∈ S, p.1 - p.2 ≤ q.1 + q.2 := fun p hp q hq ↦ by
      have h := hS p hp q hq; rw [Real.dist_eq, abs_le] at h; linarith [h.2]
    refine ⟨sSup A, Set.mem_iInter₂.mpr fun q hq ↦ ?_⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨le_csSup ⟨p₀.1 + p₀.2, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp p₀ hp₀⟩ ⟨q, hq, rfl⟩,
      csSup_le ⟨p₀.1 - p₀.2, p₀, hp₀, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hle p hp q hq)⟩

/-- Positive witness: the real line `ℝ` is hyperconvex. -/
theorem isHyperconvex_real : IsHyperconvex ℝ := fun _ _ hS ↦
  real_iInter_closedBall_nonempty_of_pair hS

/-- Positive witness: `metricNormalCoeff ℝ = 1 / 2`. -/
theorem metricNormalCoeff_real_eq_half : metricNormalCoeff ℝ = 1 / 2 :=
  isHyperconvex_real.metricNormalCoeff_eq_half

/-- Positive witness: every finite `ℓ^∞` space `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` is hyperconvex. -/
theorem isHyperconvex_piLp_top (n : ℕ) : IsHyperconvex (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := by
  intro S hSpos hSdist
  have hcoord : ∀ i : Fin n, ∃ z : ℝ, ∀ p ∈ S, dist (p.1 i) z ≤ p.2 := fun i ↦ by
    obtain ⟨z, hz⟩ := isHyperconvex_real
      ((fun p : PiLp ⊤ (fun _ : Fin n ↦ ℝ) × ℝ ↦ (p.1 i, p.2)) '' S)
      (by rintro _ ⟨p, hp, rfl⟩; exact hSpos p hp)
      (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
          exact (PiLp.dist_apply_le p.1 q.1 i).trans (hSdist p hp q hq))
    exact ⟨z, fun p hp ↦
      Metric.mem_closedBall'.mp (Set.mem_iInter₂.mp hz (p.1 i, p.2) ⟨p, hp, rfl⟩)⟩
  choose z hz using hcoord
  refine ⟨WithLp.toLp ⊤ z, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall', PiLp.dist_eq_iSup]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [iSup_of_empty] using hSpos p hp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ciSup_le fun i ↦ by simpa only [PiLp.toLp_apply] using hz i p hp

/-- Positive witness: for `n ≥ 1`, `metricNormalCoeff (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 1 / 2`. -/
theorem metricNormalCoeff_piLp_top_eq_half {n : ℕ} (hn : 0 < n) :
    metricNormalCoeff (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 1 / 2 := by
  have : Nontrivial (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := ⟨⟨WithLp.toLp ⊤ 0, WithLp.toLp ⊤ 1, fun h ↦
    by have h0 := congrArg (fun x : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ↦ x ⟨0, hn⟩) h; simp at h0⟩⟩
  exact (isHyperconvex_piLp_top n).metricNormalCoeff_eq_half

/-- Positive witness: the sequence space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) is hyperconvex. -/
theorem isHyperconvex_lp_top : IsHyperconvex (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro S hSpos hSdist
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, by simp⟩
  · have hcoord : ∀ i : ℕ, ∃ z : ℝ, ∀ p ∈ S, dist (p.1 i) z ≤ p.2 := fun i ↦ by
      obtain ⟨z, hz⟩ := isHyperconvex_real
        ((fun p : lp (fun _ : ℕ ↦ ℝ) ⊤ × ℝ ↦ (p.1 i, p.2)) '' S)
        (by rintro _ ⟨p, hp, rfl⟩; exact hSpos p hp)
        (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
            have hle : dist (p.1 i) (q.1 i) ≤ dist p.1 q.1 := by
              rw [dist_eq_norm, dist_eq_norm, ← Pi.sub_apply, ← FunLike.coe_sub]
              exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p.1 - q.1) i
            exact hle.trans (hSdist p hp q hq))
      exact ⟨z, fun p hp ↦
        Metric.mem_closedBall'.mp (Set.mem_iInter₂.mp hz (p.1 i, p.2) ⟨p, hp, rfl⟩)⟩
    choose z hz using hcoord
    have hz_mem : Memℓp z ⊤ := by
      refine memℓp_infty ⟨‖p₀.1‖ + p₀.2, ?_⟩; rintro _ ⟨i, rfl⟩
      have hi1 : ‖p₀.1 i‖ ≤ ‖p₀.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero p₀.1 i
      have hi2 : ‖z i - p₀.1 i‖ ≤ p₀.2 := by
        simpa [dist_eq_norm, norm_sub_rev] using hz i p₀ hp₀
      calc ‖z i‖ = ‖p₀.1 i + (z i - p₀.1 i)‖ := by ring_nf
        _ ≤ ‖p₀.1 i‖ + ‖z i - p₀.1 i‖ := norm_add_le _ _
        _ ≤ ‖p₀.1‖ + p₀.2 := add_le_add hi1 hi2
    refine ⟨⟨z, hz_mem⟩, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall', dist_eq_norm]
    refine lp.norm_le_of_forall_le (hSpos p hp) fun i ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq]; exact hz i p hp

/-- Positive witness: `metricNormalCoeff (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 / 2`. -/
theorem metricNormalCoeff_lp_top_eq_half : metricNormalCoeff (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 / 2 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) ⊤) := ⟨⟨0, lp.single ⊤ 0 1, fun h ↦ by
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ x 0) h; simp at h0⟩⟩
  exact isHyperconvex_lp_top.metricNormalCoeff_eq_half

/-- Strict separation between metric and Banach normal coefficients on `ℓ^∞(ℕ, ℝ)`:
`banachNormalCoeff (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1` whereas `metricNormalCoeff` equals `1 / 2`. -/
theorem banachNormalCoeff_lp_top_eq_one : banachNormalCoeff (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 := by
  refine le_antisymm (banachNormalCoeff_le_one _) ?_
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single ⊤ n 1
  let C : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := closure (convexHull ℝ (Set.range e))
  have hCne : C.Nonempty := ⟨e 0, subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have he_dist : ∀ m n, dist (e m) (e n) ≤ 1 := fun m n ↦ by
    rw [dist_eq_norm]; refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, e, lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have he_dist_eq : ∀ m n, m ≠ n → dist (e m) (e n) = 1 := fun m n hmn ↦
    le_antisymm (he_dist m n) (by
      rw [dist_eq_norm]
      simpa [e, lp.single_apply, hmn.symm] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (e m - e n) m)
  have hCdist : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ 1 :=
    diam_convexHull_closure_le zero_le_one (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact he_dist m n)
  have hCbd : Bornology.IsBounded C := (Metric.isBounded_iff_ediam_ne_top).mpr
    ((Metric.ediam_le_of_forall_dist_le hCdist).trans_lt ENNReal.ofReal_lt_top).ne
  have hCdiam : Metric.diam C = 1 :=
    le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one hCdist)
      ((he_dist_eq 0 1 zero_ne_one).symm.trans_le (Metric.dist_le_diam_of_mem hCbd
        (subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩))
        (subset_closure (subset_convexHull ℝ _ ⟨1, rfl⟩))))
  have hcheb : chebRadius C = 1 := by
    refine le_antisymm (hCdiam ▸ chebRadius_le_diam hCne hCbd) ?_
    have hrel_ge : ∀ u ∈ C, (1 : ℝ≥0∞) ≤ relativeRadius u C := by
      intro u hu
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← not_lt]; intro hlt
      have hrel_lt : relRadius u C < 1 := by
        rw [relRadius_def, ← ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
          ENNReal.ofReal_toReal (relativeRadius_ne_top_of_isBounded hCbd u)]
        exact hlt
      let ε : ℝ := (1 - relRadius u C) / 2
      obtain ⟨v, hvC, hvdist⟩ := Metric.mem_closure_iff.mp hu ε (by dsimp [ε]; linarith)
      rw [convexHull_eq_union] at hvC; simp only [Set.mem_iUnion, exists_prop] at hvC
      obtain ⟨t, hts, _, hvt⟩ := hvC
      have hidx : ∀ a : t, ∃ i : ℕ, e i = a.val := fun a ↦ hts a.property
      let idx : t → ℕ := fun a ↦ (hidx a).choose
      let m : ℕ := Finset.univ.sup idx
      have hv_zero : v (m + 1) = 0 := by
        have hcvx : Convex ℝ {w : lp (fun _ : ℕ ↦ ℝ) ⊤ | w (m + 1) = 0} := by
          intro x hx y hy a b _ _ _
          simp only [Set.mem_ofPred_eq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul] at hx hy ⊢
          rw [hx, hy]; ring
        have hsub : (t : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) ⊆
            {w : lp (fun _ : ℕ ↦ ℝ) ⊤ | w (m + 1) = 0} := fun a ha ↦ by
          have him : idx ⟨a, ha⟩ ≤ m := Finset.le_sup (Finset.mem_univ (⟨a, ha⟩ : t))
          have hne : m + 1 ≠ idx ⟨a, ha⟩ := by omega
          have heq : a = e (idx ⟨a, ha⟩) := (hidx ⟨a, ha⟩).choose_spec.symm
          rw [Set.mem_ofPred_eq, heq]; simp only [e, lp.single_apply, Pi.single_eq_of_ne hne]
        exact convexHull_min hsub hcvx hvt
      have hdist_ev : 1 ≤ dist v (e (m + 1)) := by
        rw [dist_eq_norm]; simpa [hv_zero, e, lp.single_apply] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (v - e (m + 1)) (m + 1)
      have hdist_ue : dist u (e (m + 1)) ≤ relRadius u C := dist_le_relRadius_of_isBounded hCbd
        (subset_closure (subset_convexHull ℝ _ ⟨m + 1, rfl⟩))
      have htri := dist_triangle v u (e (m + 1)); rw [dist_comm v u] at htri
      have hε_lt : ε < 1 - relRadius u C := by dsimp [ε]; linarith
      linarith
    simpa [chebRadius_def] using ENNReal.toReal_mono
      (chebyshevRadius_lt_top_of_nonempty_of_isBounded hCne hCbd).ne
      (le_chebyshevRadius_iff.mpr hrel_ge)
  exact le_csSup (banachNormalCoeff_set_bddAbove _) ⟨C, hCne, isClosed_closure,
    (convex_convexHull ℝ _).closure, hCbd, hCdiam ▸ zero_lt_one, by rw [hcheb, hCdiam, div_one]⟩

/-- The canonical discrete `{0, 1}`-valued metric space structure on `Bool`, compatible with the
discrete topology on `Bool`. -/
@[instance_reducible]
noncomputable def discreteBoolMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl) (fun a b ↦ by cases a <;> cases b <;> simp)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      have hxy : x = y := by by_contra hne; simp [hne] at hy; linarith
      exact hxy ▸ hx⟩, fun _ ↦ isOpen_discrete _⟩)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

@[simp, grind =] theorem discreteBoolMetric_dist (a b : Bool) :
    @dist Bool discreteBoolMetric.toDist a b = if a = b then 0 else 1 := rfl

/-- Under any `MetricSpace Bool`, the metric normal coefficient equals `1`. -/
theorem metricNormalCoeff_eq_one_of_bool (m : MetricSpace Bool) :
    @metricNormalCoeff Bool m = 1 := by
  let _ : MetricSpace Bool := m; refine le_antisymm (metricNormalCoeff_le_one Bool) ?_
  let d := dist false true; have hd : 0 < d := dist_pos.mpr Bool.false_ne_true
  have htf : dist true false = d := dist_comm true false
  have hAdm : IsAdmissible (Set.univ : Set Bool) := by
    rw [show (Set.univ : Set Bool) = Metric.closedBall false d from
      by ext b; cases b <;> simp [d, hd.le, htf]]
    exact isAdmissible_closedBall false hd
  have hdiam : Metric.diam (Set.univ : Set Bool) = d := by
    rw [show (Set.univ : Set Bool) = {false, true} from by ext b; cases b <;> simp,
      Metric.diam_pair]
  have hrel : ∀ x : Bool, relativeRadius x Set.univ = ENNReal.ofReal d := fun x ↦
    le_antisymm (relativeRadius_le_iff.mpr fun y _ ↦ by
      rw [edist_dist]; cases x <;> cases y <;> simp [d, htf]) (by cases x with
      | false => simpa [edist_dist, d] using
          @edist_le_relativeRadius Bool _ false true Set.univ (Set.mem_univ true)
      | true => simpa [edist_dist, d, dist_comm] using
          @edist_le_relativeRadius Bool _ true false Set.univ (Set.mem_univ false))
  have hcheb : chebRadius (Set.univ : Set Bool) = d := by
    have hcheb_eq : chebyshevRadius (Set.univ : Set Bool) = ENNReal.ofReal d :=
      le_antisymm ((chebyshevRadius_le_of_mem (Set.mem_univ false)).trans (hrel false).le)
        (le_chebyshevRadius_iff.mpr fun x _ ↦ (hrel x).ge)
    simp only [chebRadius_def, hcheb_eq, ENNReal.toReal_ofReal hd.le]
  exact le_csSup (metricNormalCoeff_set_bddAbove Bool)
    ⟨Set.univ, hAdm, hdiam ▸ hd, by rw [hcheb, hdiam, div_self hd.ne']⟩

/-- Negative nontrivial witness: on `Bool` with the discrete `{0, 1}` metric,
`metricNormalCoeff` equals `1`. -/
theorem metricNormalCoeff_bool_eq_one : @metricNormalCoeff Bool discreteBoolMetric = 1 :=
  metricNormalCoeff_eq_one_of_bool discreteBoolMetric

/-- Negative nontrivial witness: `Bool` with the discrete `{0, 1}` metric does not have uniform
metric normal structure (`¬ IsMetricUniformNormal`). -/
theorem not_isMetricUniformNormal_bool : ¬ @IsMetricUniformNormal Bool discreteBoolMetric := by
  rw [@isMetricUniformNormal_iff Bool discreteBoolMetric, metricNormalCoeff_bool_eq_one]
  exact lt_irrefl 1

/-- Negative witness: `Bool` is not hyperconvex under any `MetricSpace Bool`. -/
theorem not_isHyperconvex_bool (m : MetricSpace Bool) : ¬ @IsHyperconvex Bool m := by
  intro hX
  have h1 := metricNormalCoeff_eq_one_of_bool m
  have hhalf := @IsHyperconvex.metricNormalCoeff_eq_half Bool m _ hX
  linarith
end Witnesses
end Metric
