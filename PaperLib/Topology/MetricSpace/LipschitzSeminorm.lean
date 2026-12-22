module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Optimal Real Lipschitz Seminorms on Pseudometric Spaces

This module formalizes the global Lipschitz predicate (`Metric.IsLipschitz`) and the optimal
real-valued Lipschitz seminorm (`Metric.lipschitzSeminorm`) on maps between pseudometric spaces.
The seminorm of $f: X \to Y$ is defined as the infimum of all nonnegative real Lipschitz constants
for $f$, so every Lipschitz map attains its optimal Lipschitz constant in `ℝ≥0`, while every
non-Lipschitz map receives the explicit totalized default value `0`.

We develop the order, metric, algebraic, and convexity calculus of `Metric.IsLipschitz` and
`Metric.lipschitzSeminorm`, establish restriction monotonicity and sharp seminorm-preserving
McShane--Whitney extensions for real-valued Lipschitz maps via `LipschitzOnWith.extend_real`, and
provide nontrivial positive and negative witnesses on `ℝ`.

## Main declarations

* `Metric.IsLipschitz`, `Metric.isLipschitz_def`, `Metric.isLipschitz_iff`,
  `LipschitzWith.isLipschitz`, `Metric.isLipschitz_iff_exists_real`: global Lipschitz predicate on
  pseudometric spaces and its real-constant characterization.
* `Metric.IsLipschitz.uniformContinuous`, `Metric.IsLipschitz.continuous`,
  `Metric.isLipschitz_const`, `Metric.isLipschitz_zero`, `Metric.isLipschitz_id`,
  `Metric.IsLipschitz.comp`, `Metric.isLipschitz_dist_left`, `Metric.isLipschitz_dist_right`:
  topological regularity and basic structural closure of Lipschitz maps.
* `Metric.lipschitzSeminorm`, `Metric.lipschitzSeminorm_def`, `Metric.lipschitzSeminorm_nonneg`,
  `Metric.lipschitzSeminorm_eq_zero_of_not_isLipschitz`: optimal real Lipschitz seminorm and its
  totalized-value guard for non-Lipschitz maps.
* `Metric.lipschitzSeminorm_le_of_forall`, `Metric.dist_le_lipschitzSeminorm_mul_dist`,
  `Metric.lipschitzSeminorm_le_iff`, `Metric.IsLipschitz.lipschitzWith_lipschitzSeminorm`,
  `Metric.lipschitzSeminorm_le_coe`, `Metric.le_lipschitzSeminorm_of_mul_dist_le`: attainment and
  order characterizations of the optimal Lipschitz constant.
* `Metric.lipschitzSeminorm_const`, `Metric.lipschitzSeminorm_zero`,
  `Metric.lipschitzSeminorm_id_le_one`, `Metric.lipschitzSeminorm_id_eq_one`,
  `Metric.lipschitzSeminorm_dist_left_le_one`, `Metric.lipschitzSeminorm_dist_right_le_one`,
  `Metric.lipschitzSeminorm_comp_le`, `Metric.lipschitzSeminorm_eq_zero_iff_dist_eq_zero`,
  `Metric.lipschitzSeminorm_eq_zero_iff_const`: elementary evaluations, submultiplicativity under
  composition, and kernel characterization on metric spaces.
* `Metric.IsLipschitz.neg`, `Metric.IsLipschitz.add`, `Metric.IsLipschitz.sub`,
  `Metric.IsLipschitz.smul`, `Metric.IsLipschitz.norm`, `Metric.lipschitzSeminorm_neg`,
  `Metric.lipschitzSeminorm_add_le`, `Metric.lipschitzSeminorm_sub_le`,
  `Metric.lipschitzSeminorm_smul`, `Metric.lipschitzSeminorm_norm_le`,
  `Metric.lipschitzSeminorm_convex_comb_le`, `Metric.convex_lipschitzSeminorm_le`: seminorm
  algebra and convexity of closed Lipschitz seminorm balls into real seminormed spaces.
* `Metric.IsLipschitz.restrict`, `Metric.lipschitzSeminorm_restrict_le`,
  `Metric.IsLipschitz.abs`, `Metric.lipschitzSeminorm_abs_le`,
  `Metric.lipschitzSeminorm_max_le`, `Metric.lipschitzSeminorm_min_le`,
  `Metric.exists_isLipschitz_extension_of_lipschitzOnWith`,
  `Metric.IsLipschitz.exists_extension_lipschitzSeminorm_eq`: restriction monotonicity, real
  lattice bounds, and seminorm-preserving McShane--Whitney extension.
* `Metric.isLipschitz_mul_left`, `Metric.lipschitzSeminorm_mul_left`,
  `Metric.not_isLipschitz_sq`, `Metric.lipschitzSeminorm_sq_eq_zero`: nontrivial positive and
  negative witnesses on `ℝ`.

## Source correspondence

* — `Metric.IsLipschitz`, `Metric.lipschitzSeminorm`,
  `Metric.lipschitzSeminorm_smul`, `Metric.convex_lipschitzSeminorm_le`,
  `Metric.IsLipschitz.exists_extension_lipschitzSeminorm_eq`.
* — `Metric.IsLipschitz`, `Metric.isLipschitz_def`,
  `Metric.isLipschitz_iff`, `Metric.isLipschitz_iff_exists_real`, `Metric.lipschitzSeminorm`,
  `Metric.lipschitzSeminorm_def`, `Metric.lipschitzSeminorm_nonneg`,
  `Metric.lipschitzSeminorm_eq_zero_of_not_isLipschitz`.
* — `Metric.dist_le_lipschitzSeminorm_mul_dist`,
  `Metric.lipschitzSeminorm_le_iff`, `Metric.IsLipschitz.lipschitzWith_lipschitzSeminorm`,
  `Metric.lipschitzSeminorm_const`, `Metric.lipschitzSeminorm_id_le_one`,
  `Metric.lipschitzSeminorm_comp_le`, `Metric.lipschitzSeminorm_eq_zero_iff_const`,
  `Metric.lipschitzSeminorm_neg`, `Metric.lipschitzSeminorm_add_le`,
  `Metric.lipschitzSeminorm_sub_le`, `Metric.lipschitzSeminorm_smul`,
  `Metric.lipschitzSeminorm_convex_comb_le`, `Metric.convex_lipschitzSeminorm_le`.
* — `Metric.lipschitzSeminorm_restrict_le`,
  `Metric.lipschitzSeminorm_abs_le`, `Metric.exists_isLipschitz_extension_of_lipschitzOnWith`,
  `Metric.IsLipschitz.exists_extension_lipschitzSeminorm_eq`, `Metric.isLipschitz_mul_left`,
  `Metric.lipschitzSeminorm_mul_left`, `Metric.not_isLipschitz_sq`,
  `Metric.lipschitzSeminorm_sq_eq_zero`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Metric

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces is *Lipschitz* if it is `LipschitzWith L` for
some nonnegative real constant `L : ℝ≥0`. -/
def IsLipschitz (f : X → Y) : Prop :=
  ∃ L : ℝ≥0, LipschitzWith L f

/-- Explicit equational unfolding of `Metric.IsLipschitz`. -/
lemma isLipschitz_def (f : X → Y) :
    IsLipschitz f = ∃ L : ℝ≥0, LipschitzWith L f :=
  rfl

/-- Characterization of `Metric.IsLipschitz f` by existence of a `LipschitzWith` constant. -/
@[simp, grind =]
lemma isLipschitz_iff {f : X → Y} :
    IsLipschitz f ↔ ∃ L : ℝ≥0, LipschitzWith L f :=
  Iff.rfl

/-- Any map satisfying `LipschitzWith L f` satisfies `Metric.IsLipschitz f`. -/
lemma _root_.LipschitzWith.isLipschitz {f : X → Y} {L : ℝ≥0} (hf : LipschitzWith L f) :
    IsLipschitz f :=
  ⟨L, hf⟩

/-- Real-constant characterization of `Metric.IsLipschitz`: `f` is Lipschitz if and only if there
exists `L : ℝ` with `0 ≤ L` and `dist (f x) (f y) ≤ L * dist x y` for all `x, y : X`. -/
theorem isLipschitz_iff_exists_real {f : X → Y} :
    IsLipschitz f ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, L.coe_nonneg, hL.dist_le_mul⟩
  · rintro ⟨L, hL₀, hL⟩
    exact ⟨⟨L, hL₀⟩, LipschitzWith.of_dist_le_mul hL⟩

/-- Every Lipschitz map between pseudometric spaces is uniformly continuous. -/
theorem IsLipschitz.uniformContinuous {f : X → Y} (hf : IsLipschitz f) : UniformContinuous f :=
  let ⟨_, hL⟩ := hf; hL.uniformContinuous

/-- Every Lipschitz map between pseudometric spaces is continuous. -/
theorem IsLipschitz.continuous {f : X → Y} (hf : IsLipschitz f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- Congruence of `Metric.IsLipschitz` under pointwise equality of functions. -/
lemma isLipschitz_congr {f g : X → Y} (h : ∀ x, f x = g x) :
    IsLipschitz f ↔ IsLipschitz g := by
  rw [funext h]

/-- Every constant map between pseudometric spaces is Lipschitz. -/
theorem isLipschitz_const (y : Y) : IsLipschitz (fun _ : X ↦ y) :=
  (LipschitzWith.const y).isLipschitz

/-- The zero map into a pseudometric space with zero is Lipschitz. -/
theorem isLipschitz_zero [Zero Y] : IsLipschitz (0 : X → Y) :=
  isLipschitz_const 0

/-- The identity map on a pseudometric space is Lipschitz. -/
theorem isLipschitz_id : IsLipschitz (id : X → X) :=
  LipschitzWith.id.isLipschitz

/-- Composition of Lipschitz maps is Lipschitz. -/
theorem IsLipschitz.comp {Z : Type*} [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsLipschitz g) (hf : IsLipschitz f) : IsLipschitz (g ∘ f) :=
  let ⟨_, hLg⟩ := hg; let ⟨_, hLf⟩ := hf; (hLg.comp hLf).isLipschitz

/-- Distance to a fixed point `dist · y` is Lipschitz. -/
theorem isLipschitz_dist_left (y : X) : IsLipschitz (dist · y) :=
  (LipschitzWith.dist_left y).isLipschitz

/-- Distance from a fixed point `dist x` is Lipschitz. -/
theorem isLipschitz_dist_right (x : X) : IsLipschitz (dist x) :=
  (LipschitzWith.dist_right x).isLipschitz

/-- The *optimal real Lipschitz seminorm* of a map `f : X → Y` between pseudometric spaces,
defined as the infimum of all nonnegative real Lipschitz constants of `f`. For non-Lipschitz maps
the defining set is empty and `sInf` evaluates to the totalized default `0`. -/
noncomputable def lipschitzSeminorm (f : X → Y) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y}

/-- Explicit equational unfolding of `Metric.lipschitzSeminorm`. -/
lemma lipschitzSeminorm_def (f : X → Y) :
    lipschitzSeminorm f =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y} :=
  rfl

/-- The optimal Lipschitz seminorm is always nonnegative (including for non-Lipschitz maps). -/
theorem lipschitzSeminorm_nonneg (f : X → Y) : 0 ≤ lipschitzSeminorm f :=
  Real.sInf_nonneg fun _ hL ↦ hL.1

/-- Congruence of `Metric.lipschitzSeminorm` under pointwise equality of functions. -/
lemma lipschitzSeminorm_congr {f g : X → Y} (h : ∀ x, f x = g x) :
    lipschitzSeminorm f = lipschitzSeminorm g := by
  rw [funext h]

/-- Totalized-value guard: if `f` is not Lipschitz, then `Metric.lipschitzSeminorm f = 0`. -/
theorem lipschitzSeminorm_eq_zero_of_not_isLipschitz {f : X → Y} (hf : ¬ IsLipschitz f) :
    lipschitzSeminorm f = 0 := by
  have hempty : {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y} = ∅ := by
    ext L
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hL ↦ hf (isLipschitz_iff_exists_real.mpr ⟨L, hL⟩)
  rw [lipschitzSeminorm_def, hempty, Real.sInf_empty]

end Definitions

section BasicProperties

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Any nonnegative real global Lipschitz bound `L` for `f` bounds `Metric.lipschitzSeminorm f`
from above. -/
theorem lipschitzSeminorm_le_of_forall {f : X → Y} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y : X, dist (f x) (f y) ≤ L * dist x y) : lipschitzSeminorm f ≤ L :=
  csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hL, h⟩

/-- Attainment of the optimal Lipschitz constant: every Lipschitz map `f` satisfies
`dist (f x) (f y) ≤ lipschitzSeminorm f * dist x y` for all `x, y : X`. -/
theorem dist_le_lipschitzSeminorm_mul_dist {f : X → Y} (hf : IsLipschitz f) (x y : X) :
    dist (f x) (f y) ≤ lipschitzSeminorm f * dist x y := by
  obtain ⟨L₀, hL₀_nonneg, hL₀⟩ := isLipschitz_iff_exists_real.mp hf
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ a b : X, dist (f a) (f b) ≤ L * dist a b}.Nonempty :=
    ⟨L₀, hL₀_nonneg, hL₀⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hfx0 : dist (f x) (f y) = 0 :=
      le_antisymm (by simpa [← h0] using hL₀ x y) dist_nonneg
    simp [hfx0, ← h0]
  · have hdiv : dist (f x) (f y) / dist x y ≤ lipschitzSeminorm f :=
      le_csInf hne fun L hL ↦ (div_le_iff₀ hpos).mpr (hL.2 x y)
    exact (div_le_iff₀ hpos).mp hdiv

/-- For a Lipschitz map `f` and `0 ≤ L`, `Metric.lipschitzSeminorm f ≤ L` if and only if `L` is
a global Lipschitz constant for `f`. -/
theorem lipschitzSeminorm_le_iff {f : X → Y} (hf : IsLipschitz f) {L : ℝ} (hL : 0 ≤ L) :
    lipschitzSeminorm f ≤ L ↔ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y :=
  ⟨fun hle x y ↦ (dist_le_lipschitzSeminorm_mul_dist hf x y).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg), lipschitzSeminorm_le_of_forall hL⟩

/-- Every Lipschitz map `f` is `LipschitzWith` with its optimal nonnegative constant
`⟨lipschitzSeminorm f, lipschitzSeminorm_nonneg f⟩`. -/
theorem IsLipschitz.lipschitzWith_lipschitzSeminorm {f : X → Y} (hf : IsLipschitz f) :
    LipschitzWith ⟨lipschitzSeminorm f, lipschitzSeminorm_nonneg f⟩ f :=
  LipschitzWith.of_dist_le_mul (dist_le_lipschitzSeminorm_mul_dist hf)

/-- If `f` is `LipschitzWith L`, then `Metric.lipschitzSeminorm f ≤ L`. -/
theorem lipschitzSeminorm_le_coe {f : X → Y} {L : ℝ≥0} (hf : LipschitzWith L f) :
    lipschitzSeminorm f ≤ L :=
  lipschitzSeminorm_le_of_forall L.coe_nonneg hf.dist_le_mul

/-- Lower-bound witness for `Metric.lipschitzSeminorm`: if `f` is Lipschitz and two points satisfy
`0 < dist x y` and `M * dist x y ≤ dist (f x) (f y)`, then `M ≤ lipschitzSeminorm f`. -/
theorem le_lipschitzSeminorm_of_mul_dist_le {f : X → Y} (hf : IsLipschitz f) {x y : X} {M : ℝ}
    (hxy : 0 < dist x y) (hM : M * dist x y ≤ dist (f x) (f y)) :
    M ≤ lipschitzSeminorm f :=
  le_of_mul_le_mul_right (hM.trans (dist_le_lipschitzSeminorm_mul_dist hf x y)) hxy

/-- Every constant map has Lipschitz seminorm `0`. -/
@[simp]
theorem lipschitzSeminorm_const (y : Y) : lipschitzSeminorm (fun _ : X ↦ y) = 0 :=
  le_antisymm (lipschitzSeminorm_le_of_forall le_rfl fun _ _ ↦ by simp)
    (lipschitzSeminorm_nonneg _)

/-- The zero map has Lipschitz seminorm `0`. -/
@[simp]
theorem lipschitzSeminorm_zero [Zero Y] : lipschitzSeminorm (0 : X → Y) = 0 :=
  lipschitzSeminorm_const 0

/-- The identity map on a pseudometric space has Lipschitz seminorm at most `1`. -/
theorem lipschitzSeminorm_id_le_one : lipschitzSeminorm (id : X → X) ≤ 1 :=
  lipschitzSeminorm_le_coe LipschitzWith.id

/-- On a nontrivial metric space, the identity map has Lipschitz seminorm equal to `1`. -/
theorem lipschitzSeminorm_id_eq_one {M : Type*} [MetricSpace M] [Nontrivial M] :
    lipschitzSeminorm (id : M → M) = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact le_antisymm lipschitzSeminorm_id_le_one
    (le_lipschitzSeminorm_of_mul_dist_le isLipschitz_id (dist_pos.mpr hxy) (by simp))

/-- The distance-to-a-point map `dist · y` has Lipschitz seminorm at most `1`. -/
theorem lipschitzSeminorm_dist_left_le_one (y : X) : lipschitzSeminorm (dist · y) ≤ 1 :=
  lipschitzSeminorm_le_coe (LipschitzWith.dist_left y)

/-- The distance-from-a-point map `dist x` has Lipschitz seminorm at most `1`. -/
theorem lipschitzSeminorm_dist_right_le_one (x : X) : lipschitzSeminorm (dist x) ≤ 1 :=
  lipschitzSeminorm_le_coe (LipschitzWith.dist_right x)

/-- Submultiplicativity of `Metric.lipschitzSeminorm` under composition of Lipschitz maps. -/
theorem lipschitzSeminorm_comp_le {Z : Type*} [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsLipschitz g) (hf : IsLipschitz f) :
    lipschitzSeminorm (g ∘ f) ≤ lipschitzSeminorm g * lipschitzSeminorm f := by
  refine lipschitzSeminorm_le_of_forall
    (mul_nonneg (lipschitzSeminorm_nonneg g) (lipschitzSeminorm_nonneg f)) fun x y ↦ ?_
  calc dist (g (f x)) (g (f y))
    _ ≤ lipschitzSeminorm g * dist (f x) (f y) :=
      dist_le_lipschitzSeminorm_mul_dist hg (f x) (f y)
    _ ≤ lipschitzSeminorm g * (lipschitzSeminorm f * dist x y) :=
      mul_le_mul_of_nonneg_left (dist_le_lipschitzSeminorm_mul_dist hf x y)
        (lipschitzSeminorm_nonneg g)
    _ = (lipschitzSeminorm g * lipschitzSeminorm f) * dist x y := (mul_assoc _ _ _).symm

/-- Kernel characterization on a pseudometric codomain: a Lipschitz map has zero Lipschitz seminorm
if and only if all pairs of images lie at distance `0`. -/
theorem lipschitzSeminorm_eq_zero_iff_dist_eq_zero {f : X → Y} (hf : IsLipschitz f) :
    lipschitzSeminorm f = 0 ↔ ∀ x y : X, dist (f x) (f y) = 0 := by
  constructor
  · intro h0 x y
    have hle := dist_le_lipschitzSeminorm_mul_dist hf x y
    rw [h0, zero_mul] at hle
    exact le_antisymm hle dist_nonneg
  · intro hconst
    exact le_antisymm
      (lipschitzSeminorm_le_of_forall le_rfl fun x y ↦ by rw [hconst x y, zero_mul])
      (lipschitzSeminorm_nonneg f)

/-- Kernel characterization on a separated metric codomain: a Lipschitz map into a metric space has
Lipschitz seminorm `0` if and only if it is constant. -/
theorem lipschitzSeminorm_eq_zero_iff_const {M : Type*} [MetricSpace M] {f : X → M}
    (hf : IsLipschitz f) :
    lipschitzSeminorm f = 0 ↔ ∀ x y : X, f x = f y := by
  rw [lipschitzSeminorm_eq_zero_iff_dist_eq_zero hf]
  simp only [dist_eq_zero]

end BasicProperties

section SeminormAlgebra

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Negation preserves `Metric.IsLipschitz`. -/
theorem IsLipschitz.neg {f : X → E} (hf : IsLipschitz f) : IsLipschitz (-f) :=
  let ⟨_, hL⟩ := hf; hL.neg.isLipschitz

/-- A map into a seminormed additive group is Lipschitz if and only if its negation is Lipschitz. -/
theorem isLipschitz_neg_iff {f : X → E} : IsLipschitz (-f) ↔ IsLipschitz f :=
  ⟨fun h ↦ by simpa using h.neg, IsLipschitz.neg⟩

/-- Pointwise addition of Lipschitz maps into a seminormed additive group is Lipschitz. -/
theorem IsLipschitz.add {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (f + g) :=
  let ⟨_, hLf⟩ := hf; let ⟨_, hLg⟩ := hg; (hLf.add hLg).isLipschitz

/-- Pointwise subtraction of Lipschitz maps into a seminormed additive group is Lipschitz. -/
theorem IsLipschitz.sub {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Composing a Lipschitz map into a seminormed additive group with the norm is Lipschitz. -/
theorem IsLipschitz.norm {f : X → E} (hf : IsLipschitz f) : IsLipschitz (fun x ↦ ‖f x‖) :=
  lipschitzWith_one_norm.isLipschitz.comp hf

/-- Negation invariance of `Metric.lipschitzSeminorm` (valid for all functions `f : X → E`,
whether Lipschitz or not). -/
@[simp]
theorem lipschitzSeminorm_neg (f : X → E) : lipschitzSeminorm (-f) = lipschitzSeminorm f := by
  simp only [lipschitzSeminorm_def, Pi.neg_apply, dist_neg_neg]

/-- Subadditivity (triangle inequality) of `Metric.lipschitzSeminorm` for Lipschitz maps. -/
theorem lipschitzSeminorm_add_le {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (f + g) ≤ lipschitzSeminorm f + lipschitzSeminorm g := by
  refine lipschitzSeminorm_le_of_forall
    (add_nonneg (lipschitzSeminorm_nonneg f) (lipschitzSeminorm_nonneg g)) fun x y ↦ ?_
  calc dist ((f + g) x) ((f + g) y)
    _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le (f x) (g x) (f y) (g y)
    _ ≤ lipschitzSeminorm f * dist x y + lipschitzSeminorm g * dist x y :=
      add_le_add (dist_le_lipschitzSeminorm_mul_dist hf x y)
        (dist_le_lipschitzSeminorm_mul_dist hg x y)
    _ = (lipschitzSeminorm f + lipschitzSeminorm g) * dist x y := (add_mul _ _ _).symm

/-- Triangle inequality for differences of Lipschitz maps. -/
theorem lipschitzSeminorm_sub_le {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (f - g) ≤ lipschitzSeminorm f + lipschitzSeminorm g := by
  rw [sub_eq_add_neg]
  simpa only [lipschitzSeminorm_neg] using lipschitzSeminorm_add_le hf hg.neg

/-- Taking norms does not increase the Lipschitz seminorm of a Lipschitz map. -/
theorem lipschitzSeminorm_norm_le {f : X → E} (hf : IsLipschitz f) :
    lipschitzSeminorm (fun x ↦ ‖f x‖) ≤ lipschitzSeminorm f := by
  refine lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f) fun x y ↦ ?_
  calc dist ‖f x‖ ‖f y‖
    _ = |‖f x‖ - ‖f y‖| := Real.dist_eq _ _
    _ ≤ ‖f x - f y‖ := abs_norm_sub_norm_le (f x) (f y)
    _ = dist (f x) (f y) := (dist_eq_norm (f x) (f y)).symm
    _ ≤ lipschitzSeminorm f * dist x y := dist_le_lipschitzSeminorm_mul_dist hf x y

variable [NormedSpace ℝ E]

/-- Scalar multiplication by `c : ℝ` preserves `Metric.IsLipschitz`. -/
theorem IsLipschitz.smul {f : X → E} (c : ℝ) (hf : IsLipschitz f) : IsLipschitz (c • f) :=
  let ⟨_, hL⟩ := hf; ((lipschitzWith_smul c).comp hL).isLipschitz

/-- Scaling by a nonzero real number preserves and reflects `Metric.IsLipschitz`. -/
theorem isLipschitz_smul_iff {c : ℝ} (hc : c ≠ 0) {f : X → E} :
    IsLipschitz (c • f) ↔ IsLipschitz f := by
  refine ⟨fun h ↦ ?_, IsLipschitz.smul c⟩
  have hinv := h.smul c⁻¹
  rwa [inv_smul_smul₀ hc] at hinv

/-- Absolute homogeneity of `Metric.lipschitzSeminorm`: `lipschitzSeminorm (c • f) =
|c| * lipschitzSeminorm f` for every real scalar `c` and every map `f : X → E` (including `c = 0`
and non-Lipschitz `f`). -/
@[simp]
theorem lipschitzSeminorm_smul (c : ℝ) (f : X → E) :
    lipschitzSeminorm (c • f) = |c| * lipschitzSeminorm f := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : IsLipschitz f
    · have hle : ∀ (a : ℝ) (g : X → E), IsLipschitz g →
          lipschitzSeminorm (a • g) ≤ |a| * lipschitzSeminorm g := by
        intro a g hg
        refine lipschitzSeminorm_le_of_forall
          (mul_nonneg (abs_nonneg a) (lipschitzSeminorm_nonneg g)) fun x y ↦ ?_
        calc dist ((a • g) x) ((a • g) y)
          _ = ‖a‖ * dist (g x) (g y) := dist_smul₀ a (g x) (g y)
          _ = |a| * dist (g x) (g y) := rfl
          _ ≤ |a| * (lipschitzSeminorm g * dist x y) :=
            mul_le_mul_of_nonneg_left (dist_le_lipschitzSeminorm_mul_dist hg x y) (abs_nonneg a)
          _ = (|a| * lipschitzSeminorm g) * dist x y := (mul_assoc _ _ _).symm
      refine le_antisymm (hle c f hf) ?_
      have hback : lipschitzSeminorm f ≤ |c⁻¹| * lipschitzSeminorm (c • f) := by
        simpa only [inv_smul_smul₀ hc] using hle c⁻¹ (c • f) (hf.smul c)
      rw [abs_inv] at hback
      have hcpos : 0 < |c| := abs_pos.mpr hc
      calc |c| * lipschitzSeminorm f
        _ ≤ |c| * (|c|⁻¹ * lipschitzSeminorm (c • f)) :=
          mul_le_mul_of_nonneg_left hback hcpos.le
        _ = lipschitzSeminorm (c • f) := by field_simp [hcpos.ne']
    · have hcf : ¬ IsLipschitz (c • f) := mt (isLipschitz_smul_iff hc).mp hf
      rw [lipschitzSeminorm_eq_zero_of_not_isLipschitz hcf,
        lipschitzSeminorm_eq_zero_of_not_isLipschitz hf, mul_zero]

/-- Nonnegative linear combination bound for `Metric.lipschitzSeminorm`. -/
theorem lipschitzSeminorm_convex_comb_le {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lipschitzSeminorm (a • f + b • g) ≤
      a * lipschitzSeminorm f + b * lipschitzSeminorm g := by
  calc lipschitzSeminorm (a • f + b • g)
    _ ≤ lipschitzSeminorm (a • f) + lipschitzSeminorm (b • g) :=
      lipschitzSeminorm_add_le (hf.smul a) (hg.smul b)
    _ = |a| * lipschitzSeminorm f + |b| * lipschitzSeminorm g := by
      rw [lipschitzSeminorm_smul, lipschitzSeminorm_smul]
    _ = a * lipschitzSeminorm f + b * lipschitzSeminorm g := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- For every real threshold `M`, the closed Lipschitz seminorm ball
`{f : X → E | IsLipschitz f ∧ lipschitzSeminorm f ≤ M}` is convex over `ℝ`. -/
theorem convex_lipschitzSeminorm_le (M : ℝ) :
    Convex ℝ {f : X → E | IsLipschitz f ∧ lipschitzSeminorm f ≤ M} := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul a).add (hg.1.smul b), ?_⟩
  calc lipschitzSeminorm (a • f + b • g)
    _ ≤ a * lipschitzSeminorm f + b * lipschitzSeminorm g :=
      lipschitzSeminorm_convex_comb_le hf.1 hg.1 ha hb
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hf.2 ha)
      (mul_le_mul_of_nonneg_left hg.2 hb)
    _ = (a + b) * M := (add_mul a b M).symm
    _ = M := by rw [hab, one_mul]

end SeminormAlgebra

section RestrictionAndExtension

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Restricting a Lipschitz map to any subset `s : Set X` yields a Lipschitz map on `s`. -/
theorem IsLipschitz.restrict {f : X → Y} (hf : IsLipschitz f) (s : Set X) :
    IsLipschitz (fun x : s ↦ f x) :=
  let ⟨_, hL⟩ := hf; (hL.comp (LipschitzWith.subtypeVal s)).isLipschitz

/-- Restriction monotonicity: restricting a Lipschitz map to a subset `s : Set X` does not
increase its Lipschitz seminorm. -/
theorem lipschitzSeminorm_restrict_le {f : X → Y} (hf : IsLipschitz f) (s : Set X) :
    lipschitzSeminorm (fun x : s ↦ f x) ≤ lipschitzSeminorm f :=
  lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f) fun x y ↦
    dist_le_lipschitzSeminorm_mul_dist hf x.val y.val

/-- Taking absolute values preserves `Metric.IsLipschitz` for real-valued maps. -/
theorem IsLipschitz.abs {f : X → ℝ} (hf : IsLipschitz f) : IsLipschitz (fun x ↦ |f x|) :=
  hf.norm

/-- Taking absolute values does not increase the Lipschitz seminorm of a real-valued Lipschitz
map. -/
theorem lipschitzSeminorm_abs_le {f : X → ℝ} (hf : IsLipschitz f) :
    lipschitzSeminorm (fun x ↦ |f x|) ≤ lipschitzSeminorm f :=
  lipschitzSeminorm_norm_le hf

/-- Pointwise maximum of two real-valued Lipschitz maps is Lipschitz. -/
theorem IsLipschitz.max {f g : X → ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (fun x ↦ max (f x) (g x)) :=
  let ⟨_, hLf⟩ := hf; let ⟨_, hLg⟩ := hg; (hLf.max hLg).isLipschitz

/-- Pointwise minimum of two real-valued Lipschitz maps is Lipschitz. -/
theorem IsLipschitz.min {f g : X → ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (fun x ↦ min (f x) (g x)) :=
  let ⟨_, hLf⟩ := hf; let ⟨_, hLg⟩ := hg; (hLf.min hLg).isLipschitz

/-- The pointwise maximum of two real-valued Lipschitz maps has Lipschitz seminorm at most the
maximum of their Lipschitz seminorms. -/
theorem lipschitzSeminorm_max_le {f g : X → ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (fun x ↦ max (f x) (g x)) ≤
      max (lipschitzSeminorm f) (lipschitzSeminorm g) :=
  (lipschitzSeminorm_le_coe
    (hf.lipschitzWith_lipschitzSeminorm.max hg.lipschitzWith_lipschitzSeminorm)).trans_eq rfl

/-- The pointwise minimum of two real-valued Lipschitz maps has Lipschitz seminorm at most the
maximum of their Lipschitz seminorms. -/
theorem lipschitzSeminorm_min_le {f g : X → ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (fun x ↦ min (f x) (g x)) ≤
      max (lipschitzSeminorm f) (lipschitzSeminorm g) :=
  (lipschitzSeminorm_le_coe
    (hf.lipschitzWith_lipschitzSeminorm.min hg.lipschitzWith_lipschitzSeminorm)).trans_eq rfl

/-- McShane--Whitney extension bridge: any real-valued map satisfying `LipschitzOnWith K f s`
extends to a global Lipschitz map `g : X → ℝ` agreeing with `f` on `s` with
`lipschitzSeminorm g ≤ K`. -/
theorem exists_isLipschitz_extension_of_lipschitzOnWith {f : X → ℝ} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ g : X → ℝ, IsLipschitz g ∧ lipschitzSeminorm g ≤ K ∧ Set.EqOn f g s := by
  obtain ⟨g, hg, hEq⟩ := hf.extend_real
  exact ⟨g, hg.isLipschitz, lipschitzSeminorm_le_coe hg, hEq⟩

/-- Sharp seminorm-preserving McShane--Whitney extension: every real-valued Lipschitz map
`f : s → ℝ` on a subset `s : Set X` extends to a global Lipschitz map `g : X → ℝ` satisfying
`lipschitzSeminorm g = lipschitzSeminorm f` and agreeing with `f` on `s`. -/
theorem IsLipschitz.exists_extension_lipschitzSeminorm_eq {s : Set X} {f : s → ℝ}
    (hf : IsLipschitz f) :
    ∃ g : X → ℝ, IsLipschitz g ∧ lipschitzSeminorm g = lipschitzSeminorm f ∧
      ∀ x : s, g x = f x := by
  classical
  let K : ℝ≥0 := ⟨lipschitzSeminorm f, lipschitzSeminorm_nonneg f⟩
  let f₀ : X → ℝ := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else 0
  have hf₀ : LipschitzOnWith K f₀ s := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    simp only [f₀, dite_eq_left, hx, hy]
    exact dist_le_lipschitzSeminorm_mul_dist hf ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hle, hEq⟩ := exists_isLipschitz_extension_of_lipschitzOnWith hf₀
  have hagree : ∀ x : s, g x = f x := fun x ↦ by
    have h1 : f₀ x.val = g x.val := hEq x.property
    simpa only [f₀, dite_eq_left, x.property] using h1.symm
  have hge : lipschitzSeminorm f ≤ lipschitzSeminorm g := by
    rw [lipschitzSeminorm_congr (fun x : s ↦ (hagree x).symm)]
    exact lipschitzSeminorm_restrict_le hg s
  exact ⟨g, hg, le_antisymm hle hge, hagree⟩

end RestrictionAndExtension

section Witnesses

/-- Every linear scaling `x ↦ c * x` on `ℝ` is Lipschitz. -/
theorem isLipschitz_mul_left (c : ℝ) : IsLipschitz (fun x : ℝ ↦ c * x) := by
  have hfun : (fun x : ℝ ↦ c * x) = c • (id : ℝ → ℝ) := rfl
  rw [hfun]
  exact isLipschitz_id.smul c

/-- Exact seminorm evaluation: the linear scaling `x ↦ c * x` on `ℝ` has optimal Lipschitz
seminorm equal to `|c|`. -/
theorem lipschitzSeminorm_mul_left (c : ℝ) :
    lipschitzSeminorm (fun x : ℝ ↦ c * x) = |c| := by
  have hfun : (fun x : ℝ ↦ c * x) = c • (id : ℝ → ℝ) := rfl
  rw [hfun, lipschitzSeminorm_smul, lipschitzSeminorm_id_eq_one, mul_one]

/-- Nontrivial negative witness on `ℝ`: the squaring map `x ↦ x ^ 2` is not globally
Lipschitz. -/
theorem not_isLipschitz_sq : ¬ IsLipschitz (fun x : ℝ ↦ x ^ 2) := by
  intro hf
  obtain ⟨L, hL₀, hL⟩ := isLipschitz_iff_exists_real.mp hf
  have h := hL (L + 1) 0
  rw [Real.dist_eq, Real.dist_eq] at h
  have hpos : 0 < L + 1 := by linarith
  have hsq_nonneg : 0 ≤ (L + 1) ^ 2 := by positivity
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, abs_of_nonneg hsq_nonneg,
    abs_of_pos hpos] at h
  nlinarith

/-- Totalized-value witness: because `x ↦ x ^ 2` is not globally Lipschitz on `ℝ`, its
`Metric.lipschitzSeminorm` evaluates to `0` despite being nonconstant. -/
theorem lipschitzSeminorm_sq_eq_zero : lipschitzSeminorm (fun x : ℝ ↦ x ^ 2) = 0 :=
  lipschitzSeminorm_eq_zero_of_not_isLipschitz not_isLipschitz_sq

end Witnesses

end Metric
