module

public import PaperLib.Topology.MetricSpace.QuasiMetric.HyperconvexHull
public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Ultra-Quasi-Metric Spaces, $q$-Spherical Completeness, and Bonsangue's Space

This module develops ultra-quasi-pseudometrics (`PaperLib.Metric.IsUltraQuasiPseudometric`),
$T_0$-ultra-quasi-metrics (`PaperLib.Metric.IsT0UltraQuasiMetric`) with their induced ultrametric
on `PaperLib.Metric.Symmetrized`, supcontinuity (`PaperLib.Metric.IsSupContinuous`), the mixed
binary intersection property (`PaperLib.Metric.IsMixedBinaryIntersection`) and $q$-spherical
completeness (`PaperLib.Metric.IsQSphericallyComplete`) following Künzi and Olela Otafudu (2013),
the bridge from $q$-spherical completeness to `TauCeti.SphericallyCompleteSpace` and
`PaperLib.Metric.IsBicomplete`, and Bonsangue's canonical $q$-spherically complete
$T_0$-ultra-quasi-metric on $\mathbb{R}_{\ge 0}$ (`PaperLib.Metric.bonsangueDist`).

## Main declarations

- `PaperLib.Metric.IsUltraQuasiPseudometric`: premetric satisfying the strong (non-Archimedean)
  oriented triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$.
- `PaperLib.Metric.IsT0UltraQuasiMetric`: typeclass extending `PaperLib.Metric.IsT0QuasiMetric`
  with the strong triangle inequality, inducing `IsUltrametricDist (Symmetrized d)`.
- `PaperLib.Metric.IsSupContinuous`: continuity of $f : X \to Y$ with respect to the symmetrized
  weak-metric topologies induced by $d_X^s$ and $d_Y^s$ (agreeing with continuity between
  `PaperLib.Metric.Symmetrized dX` and `PaperLib.Metric.Symmetrized dY` under $T_0$ separation).
- `PaperLib.Metric.closedForwardBall_inter_closedBackwardBall_nonempty_iff`: nonempty
  forward-backward closed ball intersection criterion
  $C_d(x, r) \cap C_{d^{-1}}(y, s) \ne \emptyset \iff d(x, y) \le \max(r, s)$.
- `PaperLib.Metric.IsMixedBinaryIntersection`, `PaperLib.Metric.IsQSphericallyComplete`: mixed
  binary intersection property and $q$-spherical completeness, invariance under dualization and
  `PaperLib.Metric.QuasiMetricEquiv`, arbitrary-family spherical completeness and
  `TauCeti.SphericallyCompleteSpace` on `Symmetrized d`, bicompleteness
  (`PaperLib.Metric.IsQSphericallyComplete.isBicomplete`), and
  `PaperLib.Metric.isBicomplete_iff_isWeakComplete`.
- `PaperLib.Metric.bonsangueDist`: Bonsangue's $T_0$-ultra-quasi-metric on $\mathbb{R}_{\ge 0}$,
  proved $q$-spherically complete, bicomplete, and genuinely asymmetric.

## References

- H.-P. A. Künzi and O. O. Otafudu, *The ultra-quasi-metrically injective hull of a
  $T_0$-ultra-quasi-metric space*, Appl. Categ. Structures 21 (2013), 651–670.
- M. M. Bonsangue, F. van Breugel, and J. J. M. M. Rutten, *Generalized metric spaces: completion,
  topology, and powerdomains via the Yoneda embedding*, Theoret. Comput. Sci. 193 (1998), 1–51.
* Collins Amburo Agyingi, Yaé Ulrich Gaba, *Common Coupled Fixed Point Theorems for Maps in a
  $T_0$-ultra-quasi-metric Space*, arXiv:1412.1362 (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

open Metric

namespace PaperLib.Metric

/-! ### Ultra-Quasi-Pseudometrics and $T_0$-Ultra-Quasi-Metrics -/

section UltraQuasiMetric

variable {X Y : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is an *ultra-quasi-pseudometric* on $X$ if it
is a premetric ($0 \le d(x, y)$ and $d(x, x) = 0$) satisfying the strong oriented triangle
inequality $d(x, z) \le \max(d(x, y), d(y, z))$ for all $x, y, z \in X$. -/
@[expose] def IsUltraQuasiPseudometric (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsPremetric d ∧ ∀ x y z : X, d x z ≤ max (d x y) (d y z)

lemma isUltraQuasiPseudometric_def (d : X → X → ℝ) :
    IsUltraQuasiPseudometric d =
      (QuasiUniformity.IsPremetric d ∧ ∀ x y z : X, d x z ≤ max (d x y) (d y z)) := rfl

@[grind =]
lemma isUltraQuasiPseudometric_iff {d : X → X → ℝ} :
    IsUltraQuasiPseudometric d ↔
      QuasiUniformity.IsPremetric d ∧ ∀ x y z : X, d x z ≤ max (d x y) (d y z) := Iff.rfl

lemma IsUltraQuasiPseudometric.isPremetric {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d) :
    QuasiUniformity.IsPremetric d := hd.1

lemma IsUltraQuasiPseudometric.nonneg {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d)
    (x y : X) : 0 ≤ d x y := hd.1.nonneg x y

lemma IsUltraQuasiPseudometric.self {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d) (x : X) :
    d x x = 0 := hd.1.self x

lemma IsUltraQuasiPseudometric.triangle_max {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d)
    (x y z : X) : d x z ≤ max (d x y) (d y z) := hd.2 x y z

/-- Every ultra-quasi-pseudometric satisfies the additive oriented triangle inequality, hence is a
quasi-pseudometric. -/
theorem IsUltraQuasiPseudometric.isQuasiPseudometric {d : X → X → ℝ}
    (hd : IsUltraQuasiPseudometric d) : QuasiUniformity.IsQuasiPseudometric d :=
  ⟨hd.1, fun x y z ↦ (hd.triangle_max x y z).trans
    (max_le (le_add_of_nonneg_right (hd.nonneg y z)) (le_add_of_nonneg_left (hd.nonneg x y)))⟩

/-- Dualization preserves ultra-quasi-pseudometrics. -/
theorem isUltraQuasiPseudometric_dualPremetric_iff {d : X → X → ℝ} :
    IsUltraQuasiPseudometric (QuasiUniformity.dualPremetric d) ↔ IsUltraQuasiPseudometric d := by
  simp only [isUltraQuasiPseudometric_iff, QuasiUniformity.isPremetric_dualPremetric_iff,
    QuasiUniformity.dualPremetric_apply]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [max_comm]; exact h z y x
  · rw [max_comm]; exact h z y x

lemma IsUltraQuasiPseudometric.dualPremetric {d : X → X → ℝ}
    (hd : IsUltraQuasiPseudometric d) :
    IsUltraQuasiPseudometric (QuasiUniformity.dualPremetric d) :=
  isUltraQuasiPseudometric_dualPremetric_iff.mpr hd

/-- The maximum symmetrization $d^s(x, y) = \max(d(x, y), d(y, x))$ of an ultra-quasi-pseudometric
is an ultra-quasi-pseudometric. -/
theorem isUltraQuasiPseudometric_symmetrizeDist {d : X → X → ℝ}
    (hd : IsUltraQuasiPseudometric d) : IsUltraQuasiPseudometric (symmetrizeDist d) := by
  refine ⟨⟨fun x y ↦ (hd.nonneg x y).trans (le_symmetrizeDist_left d x y),
    fun x ↦ by simp [hd.self x]⟩, fun x y z ↦ ?_⟩
  simp only [symmetrizeDist_apply]
  refine max_le
    ((hd.triangle_max x y z).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((hd.triangle_max z y x).trans ?_)
  rw [max_comm]
  exact max_le_max (le_max_right _ _) (le_max_right _ _)

/-- Pulling back an ultra-quasi-pseudometric along any map yields an ultra-quasi-pseudometric. -/
theorem IsUltraQuasiPseudometric.comp {d : Y → Y → ℝ} (hd : IsUltraQuasiPseudometric d)
    (f : X → Y) : IsUltraQuasiPseudometric (fun x₁ x₂ ↦ d (f x₁) (f x₂)) :=
  ⟨⟨fun x₁ x₂ ↦ hd.nonneg (f x₁) (f x₂), fun x ↦ hd.self (f x)⟩,
    fun x₁ x₂ x₃ ↦ hd.triangle_max (f x₁) (f x₂) (f x₃)⟩

/-- A real-valued binary function $d : X \to X \to \mathbb{R}$ is a *$T_0$-ultra-quasi-metric* on
$X$ if it is a $T_0$-quasi-metric satisfying the strong (non-Archimedean) triangle inequality
$d(x, z) \le \max(d(x, y), d(y, z))$. -/
class IsT0UltraQuasiMetric {X : Type*} (d : X → X → ℝ) : Prop extends IsT0QuasiMetric d where
  /-- Strong oriented triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$. -/
  triangle_max : ∀ x y z : X, d x z ≤ max (d x y) (d y z)

@[grind =]
theorem isT0UltraQuasiMetric_iff {d : X → X → ℝ} :
    IsT0UltraQuasiMetric d ↔
      IsUltraQuasiPseudometric d ∧ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y :=
  ⟨fun h ↦ ⟨⟨h.isPremetric, h.triangle_max⟩, h.eq_of_eq_zero⟩,
    fun ⟨hu, heq⟩ ↦
      { toIsT0QuasiMetric := ⟨hu.isQuasiPseudometric, heq⟩, triangle_max := hu.triangle_max }⟩

theorem IsT0UltraQuasiMetric.isUltraQuasiPseudometric (d : X → X → ℝ)
    [hd : IsT0UltraQuasiMetric d] : IsUltraQuasiPseudometric d :=
  ⟨hd.isPremetric, hd.triangle_max⟩

/-- Strong triangle inequality for a $T_0$-ultra-quasi-metric. -/
theorem IsT0UltraQuasiMetric.dist_triangle_max (d : X → X → ℝ) [hd : IsT0UltraQuasiMetric d]
    (x y z : X) : d x z ≤ max (d x y) (d y z) := hd.triangle_max x y z

/-- Dualization preserves $T_0$-ultra-quasi-metrics. -/
instance instIsT0UltraQuasiMetricDualPremetric {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d] :
    IsT0UltraQuasiMetric (QuasiUniformity.dualPremetric d) where
  triangle_max x y z := (isUltraQuasiPseudometric_dualPremetric_iff.mpr
    hd.isUltraQuasiPseudometric).triangle_max x y z

/-- Restricting a $T_0$-ultra-quasi-metric to any subset $A \subseteq X$ yields a
$T_0$-ultra-quasi-metric. -/
instance instIsT0UltraQuasiMetricRestrictQuasiMetric {d : X → X → ℝ}
    [hd : IsT0UltraQuasiMetric d] (A : Set X) :
    IsT0UltraQuasiMetric (restrictQuasiMetric d A) where
  triangle_max x y z := hd.triangle_max x.val y.val z.val

/-- Pulling back a $T_0$-ultra-quasi-metric along an injective map yields a
$T_0$-ultra-quasi-metric. -/
theorem IsT0UltraQuasiMetric.pullback (d : X → X → ℝ) [hd : IsT0UltraQuasiMetric d] {f : Y → X}
    (hf : Injective f) : IsT0UltraQuasiMetric (fun y₁ y₂ ↦ d (f y₁) (f y₂)) :=
  isT0UltraQuasiMetric_iff.mpr ⟨hd.isUltraQuasiPseudometric.comp f,
    fun _ _ h₁ h₂ ↦ hf (IsT0QuasiMetric.eq_of_eq_zero h₁ h₂)⟩

/-- On any ultrametric space, `dist` is a $T_0$-ultra-quasi-metric. -/
instance instIsT0UltraQuasiMetricDist [MetricSpace X] [IsUltrametricDist X] :
    IsT0UltraQuasiMetric (dist : X → X → ℝ) where
  triangle_max := IsUltrametricDist.dist_triangle_max

/-- The symmetrized metric space `PaperLib.Metric.Symmetrized d` of a $T_0$-ultra-quasi-metric is
an ultrametric space (`IsUltrametricDist`). -/
instance instIsUltrametricDistSymmetrized {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d] :
    IsUltrametricDist (Symmetrized d) where
  dist_triangle_max x y z := by
    simp only [dist_symmetrized_def]
    exact (isUltraQuasiPseudometric_symmetrizeDist hd.isUltraQuasiPseudometric).triangle_max
      (ofSymm d x) (ofSymm d y) (ofSymm d z)

end UltraQuasiMetric

/-! ### Supcontinuity -/

section SupContinuity

variable {X Y Z : Type*}

/-- A map $f : (X, d_X) \to (Y, d_Y)$ between ultra-quasi-pseudometric spaces (or arbitrary
binary distance spaces) is *supcontinuous* if it is continuous with respect to the symmetrized
weak-metric topologies induced by $d_X^s$ and $d_Y^s$. -/
@[expose] def IsSupContinuous (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  @Continuous X Y (weakMetricTopology (Metric.symmetrizeDist dX))
    (weakMetricTopology (Metric.symmetrizeDist dY)) f

lemma isSupContinuous_def (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsSupContinuous dX dY f =
      @Continuous X Y (weakMetricTopology (Metric.symmetrizeDist dX))
        (weakMetricTopology (Metric.symmetrizeDist dY)) f := rfl

@[grind =]
lemma isSupContinuous_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} :
    IsSupContinuous dX dY f ↔
      @Continuous X Y (weakMetricTopology (Metric.symmetrizeDist dX))
        (weakMetricTopology (Metric.symmetrizeDist dY)) f := Iff.rfl

/-- The identity map is supcontinuous. -/
theorem isSupContinuous_id (dX : X → X → ℝ) :
    IsSupContinuous dX dX (id : X → X) :=
  @continuous_id X (weakMetricTopology (Metric.symmetrizeDist dX))

/-- Composition of supcontinuous maps is supcontinuous. -/
theorem IsSupContinuous.comp {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {g : Y → Z} {f : X → Y} (hg : IsSupContinuous dY dZ g) (hf : IsSupContinuous dX dY f) :
    IsSupContinuous dX dZ (g ∘ f) :=
  @Continuous.comp _ _ _ (weakMetricTopology (Metric.symmetrizeDist dX))
    (weakMetricTopology (Metric.symmetrizeDist dY))
    (weakMetricTopology (Metric.symmetrizeDist dZ)) _ _ hg hf

/-- Every quasi-nonexpansive map is supcontinuous. -/
theorem IsQuasiNonexpansive.isSupContinuous {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y}
    (hf : IsQuasiNonexpansive dX dY f) : IsSupContinuous dX dY f := by
  rw [isSupContinuous_iff, @continuous_def X Y (weakMetricTopology (Metric.symmetrizeDist dX))
    (weakMetricTopology (Metric.symmetrizeDist dY))]
  intro s hs
  rw [isOpen_weakMetricTopology_iff] at hs ⊢
  intro x hx
  obtain ⟨r, hr, hsub⟩ := hs (f x) hx
  exact ⟨r, hr, fun y hy ↦ hsub (lt_of_le_of_lt (hf.symmetrizeDist x y) hy)⟩

private lemma isOpen_preimage_toSymm_iff {W : Type*} (d : W → W → ℝ) [IsT0QuasiMetric d]
    (s : Set (Symmetrized d)) :
    @IsOpen W (weakMetricTopology (Metric.symmetrizeDist d)) (toSymm d ⁻¹' s) ↔ IsOpen s := by
  rw [isOpen_weakMetricTopology_iff, Metric.isOpen_iff]
  refine ⟨fun h p hp ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨r, hr, hsub⟩ := h (ofSymm d p) (by simpa using hp)
    refine ⟨r, hr, fun q hq ↦ ?_⟩
    rw [Metric.mem_ball, dist_symmetrized_def, symmetrizeDist_comm] at hq
    simpa using hsub hq
  · obtain ⟨r, hr, hsub⟩ := h (toSymm d x) hx
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hy' : toSymm d y ∈ Metric.ball (toSymm d x) r := by
      rw [Metric.mem_ball, dist_symmetrized_def, ofSymm_toSymm, ofSymm_toSymm, symmetrizeDist_comm]
      exact hy
    exact hsub hy'

/-- When $d_X$ and $d_Y$ are $T_0$-quasi-metrics, `PaperLib.Metric.IsSupContinuous dX dY f` is
equivalent to continuity of `toSymm dY ∘ f ∘ ofSymm dX` between `PaperLib.Metric.Symmetrized dX`
and `PaperLib.Metric.Symmetrized dY`. -/
theorem isSupContinuous_iff_continuous_symmetrized {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] {f : X → Y} :
    IsSupContinuous dX dY f ↔ Continuous (toSymm dY ∘ f ∘ ofSymm dX) := by
  rw [isSupContinuous_iff, @continuous_def X Y (weakMetricTopology (Metric.symmetrizeDist dX))
    (weakMetricTopology (Metric.symmetrizeDist dY)), continuous_def]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hs' := h (toSymm dY ⁻¹' s) ((isOpen_preimage_toSymm_iff dY s).mpr hs)
    have heq : toSymm dX ⁻¹' ((toSymm dY ∘ f ∘ ofSymm dX) ⁻¹' s) = f ⁻¹' (toSymm dY ⁻¹' s) := by
      ext x; simp
    exact (isOpen_preimage_toSymm_iff dX _).mp (heq ▸ hs')
  · have hs' := h (ofSymm dY ⁻¹' s) ((isOpen_preimage_toSymm_iff dY (ofSymm dY ⁻¹' s)).mp (by
      have heq : toSymm dY ⁻¹' (ofSymm dY ⁻¹' s) = s := by ext y; simp
      rwa [heq]))
    have heq : toSymm dX ⁻¹' ((toSymm dY ∘ f ∘ ofSymm dX) ⁻¹' (ofSymm dY ⁻¹' s)) = f ⁻¹' s := by
      ext x; simp
    exact heq ▸ (isOpen_preimage_toSymm_iff dX _).mpr hs'

end SupContinuity

/-! ### Mixed Binary Intersection Property and $q$-Spherical Completeness -/

section QSphericalCompleteness

universe u v

/-- **Künzi–Olela Otafudu intersection criterion**: in an ultra-quasi-pseudometric space $(X, d)$,
the forward closed ball $C_d(x, r)$ and backward closed ball $C_{d^{-1}}(y, s)$ ($r, s \ge 0$)
intersect if and only if $d(x, y) \le \max(r, s)$. -/
theorem closedForwardBall_inter_closedBackwardBall_nonempty_iff {X : Type*} {d : X → X → ℝ}
    (hd : IsUltraQuasiPseudometric d) {x y : X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (closedForwardBall d x r ∩ closedBackwardBall d y s).Nonempty ↔ d x y ≤ max r s := by
  refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun hle ↦ ?_⟩
  · exact (hd.triangle_max x z y).trans (max_le_max hzx hzy)
  · rcases le_total r s with hrs | hsr
    · refine ⟨x, ?_, ?_⟩
      · simpa [mem_closedForwardBall, hd.self x] using hr
      · rw [mem_closedBackwardBall]; exact hle.trans_eq (max_eq_right hrs)
    · refine ⟨y, ?_, ?_⟩
      · rw [mem_closedForwardBall]; exact hle.trans_eq (max_eq_left hsr)
      · simpa [mem_closedBackwardBall, hd.self y] using hs

/-- A family $(C_d(x_i, r_i), C_{d^{-1}}(x_i, s_i))_{i \in I}$ with nonnegative radii $r_i, s_i$
has the *mixed binary intersection property* if $d(x_i, x_j) \le \max(r_i, s_j)$ for all
$i, j \in I$. -/
@[expose] def IsMixedBinaryIntersection {X I : Type*} (d : X → X → ℝ) (x : I → X)
    (r s : I → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, d (x i) (x j) ≤ max (r i) (s j)

lemma isMixedBinaryIntersection_def {X I : Type*} (d : X → X → ℝ) (x : I → X) (r s : I → ℝ) :
    IsMixedBinaryIntersection d x r s =
      ((∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, d (x i) (x j) ≤ max (r i) (s j)) := rfl

@[grind =]
lemma isMixedBinaryIntersection_iff {X I : Type*} {d : X → X → ℝ} {x : I → X} {r s : I → ℝ} :
    IsMixedBinaryIntersection d x r s ↔
      (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, d (x i) (x j) ≤ max (r i) (s j) := Iff.rfl

/-- An ultra-quasi-pseudometric space $(X, d)$ is *$q$-spherically complete* if every family
$(x_i, r_i, s_i)_{i \in I}$ with the mixed binary intersection property has nonempty common
intersection $\bigcap_{i \in I} (C_d(x_i, r_i) \cap C_{d^{-1}}(x_i, s_i))$. Applying this to the
empty index type forces $X$ to be nonempty. -/
@[expose] def IsQSphericallyComplete {X : Type u} (d : X → X → ℝ) : Prop :=
  ∀ ⦃I : Type u⦄ (x : I → X) (r s : I → ℝ), IsMixedBinaryIntersection d x r s →
    (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty

lemma isQSphericallyComplete_def {X : Type u} (d : X → X → ℝ) :
    IsQSphericallyComplete d =
      (∀ ⦃I : Type u⦄ (x : I → X) (r s : I → ℝ), IsMixedBinaryIntersection d x r s →
        (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty) :=
  rfl

@[grind =]
lemma isQSphericallyComplete_iff {X : Type u} {d : X → X → ℝ} :
    IsQSphericallyComplete d ↔
      ∀ ⦃I : Type u⦄ (x : I → X) (r s : I → ℝ), IsMixedBinaryIntersection d x r s →
        (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty :=
  Iff.rfl

/-- Every $q$-spherically complete space is nonempty. -/
theorem IsQSphericallyComplete.nonempty {X : Type u} {d : X → X → ℝ}
    (hq : IsQSphericallyComplete d) : Nonempty X := by
  obtain ⟨w, -⟩ := hq (I := PEmpty.{u + 1}) PEmpty.elim PEmpty.elim PEmpty.elim
    ⟨fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  exact ⟨w⟩

/-- Universe-polymorphic double-ball intersection property of a $q$-spherically complete space
for an arbitrary index sort `I : Sort v`. -/
theorem IsQSphericallyComplete.iInter_nonempty {X : Type u} {I : Sort v} {d : X → X → ℝ}
    (hq : IsQSphericallyComplete d) (x : I → X) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hcompat : ∀ i j, d (x i) (x j) ≤ max (r i) (s j)) :
    (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty := by
  by_cases hI : Nonempty I
  · let S : Set X := Set.range x
    let R : S → ℝ := fun p ↦ ⨅ i : {i : I // x i = p.val}, r i.val
    let T : S → ℝ := fun p ↦ ⨅ i : {i : I // x i = p.val}, s i.val
    have hne : ∀ p : S, Nonempty {i : I // x i = p.val} := fun p ↦ let ⟨i, hi⟩ :=
        p.property; ⟨⟨i, hi⟩⟩
    have hBddR : ∀ p : S, BddBelow (Set.range fun i : {i : I // x i = p.val} ↦ r i.val) := fun _ ↦
      ⟨0, Set.forall_mem_range.mpr fun i ↦ hr i.val⟩
    have hBddT : ∀ p : S, BddBelow (Set.range fun i : {i : I // x i = p.val} ↦ s i.val) := fun _ ↦
      ⟨0, Set.forall_mem_range.mpr fun i ↦ hs i.val⟩
    have hR : ∀ p : S, 0 ≤ R p := fun p ↦ @le_ciInf _ _ _ (hne p) _ _ fun i ↦ hr i.val
    have hT : ∀ p : S, 0 ≤ T p := fun p ↦ @le_ciInf _ _ _ (hne p) _ _ fun i ↦ hs i.val
    have hcompatS : ∀ p q : S, d p.val q.val ≤ max (R p) (T q) := fun p q ↦ by
      by_contra! hgt
      have hRlt : (⨅ i : {i : I // x i = p.val}, r i.val) < d p.val q.val :=
        hgt.trans_le' (le_max_left _ _)
      have hTlt : (⨅ j : {j : I // x j = q.val}, s j.val) < d p.val q.val :=
        hgt.trans_le' (le_max_right _ _)
      have := hne p
      have := hne q
      obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (f := fun i : {i : I // x i = p.val} ↦ r i.val) hRlt
      obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt (f := fun j : {j : I // x j = q.val} ↦ s j.val) hTlt
      have hle := hcompat i.val j.val
      rw [i.property, j.property] at hle
      exact (max_lt hi hj).not_ge hle
    obtain ⟨w, hw⟩ := hq (fun p : S ↦ p.val) R T ⟨hR, hT, hcompatS⟩
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hwp := Set.mem_iInter.mp hw ⟨x i, ⟨i, rfl⟩⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwp ⊢
    exact ⟨hwp.1.trans (ciInf_le (hBddR ⟨x i, ⟨i, rfl⟩⟩) ⟨i, rfl⟩),
      hwp.2.trans (ciInf_le (hBddT ⟨x i, ⟨i, rfl⟩⟩) ⟨i, rfl⟩)⟩
  · obtain ⟨w⟩ := hq.nonempty
    exact ⟨w, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

private lemma isQSphericallyComplete_of_quasiMetricEquiv {X : Type u} {Y : Type v}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (e : QuasiMetricEquiv dX dY)
    (hX : IsQSphericallyComplete dX) : IsQSphericallyComplete dY := by
  rintro I y r s ⟨hr, hs, hcompat⟩
  have hcompat' : ∀ i j, dX (e.symm (y i)) (e.symm (y j)) ≤ max (r i) (s j) := fun i j ↦ by
    rw [← e.map_dist (e.symm (y i)) (e.symm (y j)), e.apply_symm_apply, e.apply_symm_apply]
    exact hcompat i j
  obtain ⟨w, hw⟩ := hX.iInter_nonempty (fun i ↦ e.symm (y i)) r s hr hs hcompat'
  refine ⟨e w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwi ⊢
  exact ⟨by rw [← e.apply_symm_apply (y i), e.map_dist]; exact hwi.1,
    by rw [← e.apply_symm_apply (y i), e.map_dist]; exact hwi.2⟩

/-- $q$-spherical completeness is invariant under `PaperLib.Metric.QuasiMetricEquiv`. -/
theorem QuasiMetricEquiv.isQSphericallyComplete_iff {X : Type u} {Y : Type v}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (e : QuasiMetricEquiv dX dY) :
    IsQSphericallyComplete dX ↔ IsQSphericallyComplete dY :=
  ⟨isQSphericallyComplete_of_quasiMetricEquiv e,
    isQSphericallyComplete_of_quasiMetricEquiv e.symm⟩

private lemma isQSphericallyComplete_dualPremetric_of {X : Type u} {d : X → X → ℝ}
    (hd : IsQSphericallyComplete d) : IsQSphericallyComplete (QuasiUniformity.dualPremetric d) := by
  rintro I x r s ⟨hr, hs, hcompat⟩
  obtain ⟨w, hw⟩ := hd x s r ⟨hs, hr, fun i j ↦ by rw [max_comm]; exact hcompat j i⟩
  refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwi ⊢
  exact ⟨hwi.2, hwi.1⟩

/-- **Künzi–Olela Otafudu**: $(X, d)$ is $q$-spherically complete if and only if its dual
$(X, d^{-1})$ is $q$-spherically complete. -/
theorem isQSphericallyComplete_dualPremetric_iff {X : Type u} {d : X → X → ℝ} :
    IsQSphericallyComplete (QuasiUniformity.dualPremetric d) ↔ IsQSphericallyComplete d :=
  ⟨fun h ↦
      QuasiUniformity.dualPremetric_dualPremetric d ▸ isQSphericallyComplete_dualPremetric_of h,
    isQSphericallyComplete_dualPremetric_of⟩

/-- **Künzi–Olela Otafudu (arbitrary-family spherical completeness of $d^s$)**: if $(X, d)$ is a
$q$-spherically complete $T_0$-ultra-quasi-metric space, then every pairwise-intersecting family
of closed balls with nonnegative radii in `PaperLib.Metric.Symmetrized d` has nonempty
intersection. -/
theorem IsQSphericallyComplete.iInter_closedBall_symmetrized_nonempty {X : Type u}
    {I : Sort v} {d : X → X → ℝ} [IsT0UltraQuasiMetric d] (hq : IsQSphericallyComplete d)
    (c : I → Symmetrized d) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpair : ∀ i j, (closedBall (c i) (r i) ∩ closedBall (c j) (r j)).Nonempty) :
    (⋂ i, closedBall (c i) (r i)).Nonempty := by
  have hcompat : ∀ i j, d (ofSymm d (c i)) (ofSymm d (c j)) ≤ max (r i) (r j) := fun i j ↦ by
    obtain ⟨z, hzi, hzj⟩ := hpair i j
    rw [mem_closedBall, dist_symmetrized_def] at hzi hzj
    have h1 : d (ofSymm d (c i)) (ofSymm d z) ≤ r i :=
      (le_symmetrizeDist_right d _ _).trans hzi
    have h2 : d (ofSymm d z) (ofSymm d (c j)) ≤ r j :=
      (le_symmetrizeDist_left d _ _).trans hzj
    exact (IsT0UltraQuasiMetric.dist_triangle_max d _ _ _).trans (max_le_max h1 h2)
  obtain ⟨w, hw⟩ := hq.iInter_nonempty (fun i ↦ ofSymm d (c i)) r r hr hr hcompat
  refine ⟨toSymm d w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwi
  rw [mem_closedBall, dist_symmetrized_def, ofSymm_toSymm, symmetrizeDist_comm,
    symmetrizeDist_apply]
  exact max_le hwi.1 hwi.2

/-- If $(X, d)$ is a $q$-spherically complete $T_0$-ultra-quasi-metric space, then
`PaperLib.Metric.Symmetrized d` satisfies `TauCeti.SphericallyCompleteSpace`. -/
theorem IsQSphericallyComplete.sphericallyCompleteSpace_symmetrized {X : Type u}
    {d : X → X → ℝ} [IsT0UltraQuasiMetric d] (hq : IsQSphericallyComplete d) :
    TauCeti.SphericallyCompleteSpace (Symmetrized d) where
  nonempty_iInter_closedBall {c r} hr hanti :=
    hq.iInter_closedBall_symmetrized_nonempty c r hr fun i j ↦ by
      rcases le_total i j with hij | hji
      · exact ⟨c j, hanti hij (mem_closedBall_self (hr j)), mem_closedBall_self (hr j)⟩
      · exact ⟨c i, mem_closedBall_self (hr i), hanti hji (mem_closedBall_self (hr i))⟩

/-- **Künzi–Olela Otafudu**: every $q$-spherically complete $T_0$-ultra-quasi-metric space is
bicomplete (`PaperLib.Metric.IsBicomplete d`). -/
theorem IsQSphericallyComplete.isBicomplete {X : Type u} {d : X → X → ℝ}
    [IsT0UltraQuasiMetric d] (hq : IsQSphericallyComplete d) : IsBicomplete d := by
  rw [isBicomplete_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let r : ℕ → ℝ := fun n ↦ ⨆ k : ℕ, dist (u n) (u (n + k))
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ ↦ dist (u n) (u (n + k))) := fun n ↦ by
    let B₀ : ℝ := (Finset.range (N₁ + 1)).fold max 0 fun j ↦ dist (u n) (u j)
    refine ⟨max (dist (u n) (u N₁) + 1) B₀, fun y ⟨k, hk⟩ ↦ hk ▸ ?_⟩
    by_cases hkn : n + k ≤ N₁
    · exact le_trans ((Finset.le_fold_max _).mpr
        (Or.inr ⟨n + k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), le_rfl⟩)) (le_max_right _ _)
    · have htri := dist_triangle (u n) (u N₁) (u (n + k))
      have hlt := hN₁ N₁ le_rfl (n + k) (le_of_not_ge hkn)
      exact le_trans (by linarith) (le_max_left _ _)
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦ le_trans (by simp) (le_ciSup (hbdd n) 0)
  have hcompat : ∀ m n : ℕ, d (ofSymm d (u m)) (ofSymm d (u n)) ≤ max (r m) (r n) := fun m n ↦ by
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1 : d (ofSymm d (u m)) (ofSymm d (u (m + k))) ≤ dist (u m) (u (m + k)) := by
        rw [dist_symmetrized_def]; exact le_symmetrizeDist_left d _ _
      exact h1.trans ((le_ciSup (hbdd m) k).trans (le_max_left _ _))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h1 : d (ofSymm d (u (n + k))) (ofSymm d (u n)) ≤ dist (u n) (u (n + k)) := by
        rw [dist_symmetrized_def]; exact le_symmetrizeDist_right d _ _
      exact h1.trans ((le_ciSup (hbdd n) k).trans (le_max_right _ _))
  obtain ⟨w, hw⟩ := hq.iInter_nonempty (fun n ↦ ofSymm d (u n)) r r hr_nonneg hr_nonneg hcompat
  refine ⟨toSymm d w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrn : r n ≤ ε / 2 := ciSup_le fun k ↦ (hN n hn (n + k) (hn.trans (Nat.le_add_right n k))).le
  have hwn := Set.mem_iInter.mp hw n
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwn
  have hdist : dist (u n) (toSymm d w) ≤ r n := by
    rw [dist_symmetrized_def, ofSymm_toSymm, symmetrizeDist_apply]; exact max_le hwn.1 hwn.2
  linarith

/-- For any $T_0$-quasi-metric $d$, bicompleteness (`PaperLib.Metric.IsBicomplete d`) is equivalent
to weak completeness (`PaperLib.Metric.IsWeakComplete`) of its symmetrization $d^s$, which remains
well-defined on ultra-quasi-pseudometrics without $T_0$ separation. -/
theorem isBicomplete_iff_isWeakComplete {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsBicomplete d ↔ IsWeakComplete (symmetrizeDist d) := by
  rw [isBicomplete_iff, ← isWeakComplete_dist_iff_completeSpace, isWeakComplete_iff,
    isWeakComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hu' : IsWeakCauchy (dist : Symmetrized d → Symmetrized d → ℝ) (toSymm d ∘ u) := by
      simpa only [isWeakCauchy_iff, comp_apply, dist_toSymm] using hu
    obtain ⟨p, hp⟩ := h (toSymm d ∘ u) hu'
    exact ⟨ofSymm d p, by simpa only [comp_apply, ← dist_toSymm, toSymm_ofSymm] using hp⟩
  · have hu' : IsWeakCauchy (symmetrizeDist d) (ofSymm d ∘ u) := by
      simpa only [isWeakCauchy_iff, comp_apply, ← dist_symmetrized_def] using hu
    obtain ⟨x, hx⟩ := h (ofSymm d ∘ u) hu'
    exact ⟨toSymm d x, by simpa only [comp_apply, dist_symmetrized_def, ofSymm_toSymm] using hx⟩

end QSphericalCompleteness

/-! ### Bonsangue's $T_0$-Ultra-Quasi-Metric Space -/

section Bonsangue

/-- **Bonsangue's $T_0$-ultra-quasi-metric** on $\mathbb{R}_{\ge 0}$: $n(x, y) = x$ if $x > y$
and $n(x, y) = 0$ if $x \le y$. -/
@[expose] noncomputable def bonsangueDist (x y : ℝ≥0) : ℝ := if y < x then (x : ℝ) else 0

lemma bonsangueDist_def :
    bonsangueDist = fun x y : ℝ≥0 ↦ if y < x then (x : ℝ) else 0 := rfl

@[simp, grind =]
lemma bonsangueDist_apply (x y : ℝ≥0) :
    bonsangueDist x y = if y < x then (x : ℝ) else 0 := rfl

lemma bonsangueDist_eq_of_lt {x y : ℝ≥0} (h : y < x) : bonsangueDist x y = (x : ℝ) := by
  simp [bonsangueDist_apply, h]

lemma bonsangueDist_eq_zero_of_le {x y : ℝ≥0} (h : x ≤ y) : bonsangueDist x y = 0 := by
  simp [bonsangueDist_apply, not_lt.mpr h]

/-- Bonsangue's distance `PaperLib.Metric.bonsangueDist` is a $T_0$-ultra-quasi-metric on
$\mathbb{R}_{\ge 0}$. -/
instance instIsT0UltraQuasiMetricBonsangueDist : IsT0UltraQuasiMetric bonsangueDist := by
  refine isT0UltraQuasiMetric_iff.mpr ⟨⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y z ↦ ?_⟩, ?_⟩
  · rw [bonsangueDist_apply]; split_ifs <;> [exact x.val_nonneg; exact le_rfl]
  · simp [bonsangueDist_apply]
  · by_cases hxz : z < x
    · rw [bonsangueDist_eq_of_lt hxz]
      by_cases hxy : y < x
      · rw [bonsangueDist_eq_of_lt hxy]; exact le_max_left _ _
      · have hyz : z < y := lt_of_lt_of_le hxz (le_of_not_gt hxy)
        rw [bonsangueDist_eq_of_lt hyz]
        exact le_trans (NNReal.coe_le_coe.mpr (le_of_not_gt hxy)) (le_max_right _ _)
    · rw [bonsangueDist_eq_zero_of_le (le_of_not_gt hxz)]
      refine le_max_of_le_left ?_
      rw [bonsangueDist_apply]; split_ifs <;> [exact x.val_nonneg; exact le_rfl]
  · intro x y hxy hyx
    by_contra hne
    rcases lt_trichotomy x y with hlt | heq | hgt
    · rw [bonsangueDist_eq_of_lt hlt] at hyx
      have hy0 : y = 0 := NNReal.coe_eq_zero.mp hyx
      exact hlt.not_ge (hy0 ▸ x.val_nonneg)
    · exact hne heq
    · rw [bonsangueDist_eq_of_lt hgt] at hxy
      have hx0 : x = 0 := NNReal.coe_eq_zero.mp hxy
      exact hgt.not_ge (hx0 ▸ y.val_nonneg)

/-- Formula for the symmetrized distance of Bonsangue's space:
$n^s(x, y) = \max(x, y)$ if $x \ne y$ and $0$ if $x = y$. -/
theorem symmetrizeDist_bonsangueDist_eq (x y : ℝ≥0) :
    symmetrizeDist bonsangueDist x y = if x = y then 0 else max (x : ℝ) (y : ℝ) := by
  rw [symmetrizeDist_apply]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt.ne, hlt, hlt.not_gt, max_eq_right (NNReal.coe_le_coe.mpr hlt.le)]
  · simp
  · simp [hgt.ne', hgt, hgt.not_gt, max_eq_left (NNReal.coe_le_coe.mpr hgt.le)]

/-- Bonsangue's space $(\mathbb{R}_{\ge 0}, n)$ is $q$-spherically complete. -/
theorem isQSphericallyComplete_bonsangueDist : IsQSphericallyComplete bonsangueDist := by
  rintro I x r s ⟨hr, hs, hcompat⟩
  let A : Set ℝ := {a : ℝ | ∃ i : I, (x i : ℝ) = a ∧ r i < a}
  by_cases hA : A.Nonempty
  · obtain ⟨_, i₀, rfl, hi₀⟩ := hA
    have hBdd : BddAbove A := by
      refine ⟨max (x i₀ : ℝ) (s i₀), ?_⟩
      rintro _ ⟨i, rfl, hi⟩
      by_cases hle : x i ≤ x i₀
      · exact (NNReal.coe_le_coe.mpr hle).trans (le_max_left _ _)
      · have hlt : x i₀ < x i := lt_of_not_ge hle
        have hcomp := hcompat i i₀
        rw [bonsangueDist_eq_of_lt hlt] at hcomp
        rcases le_max_iff.mp hcomp with h1 | h2
        · exact False.elim (hi.not_ge h1)
        · exact h2.trans (le_max_right _ _)
    have hw_nn : 0 ≤ sSup A := (x i₀).val_nonneg.trans (le_csSup hBdd ⟨i₀, rfl, hi₀⟩)
    let w : ℝ≥0 := ⟨sSup A, hw_nn⟩
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
    refine ⟨?_, ?_⟩
    · by_cases hi : r i < (x i : ℝ)
      · have hle : (x i : ℝ) ≤ (w : ℝ) := le_csSup hBdd ⟨i, rfl, hi⟩
        rw [bonsangueDist_eq_zero_of_le (NNReal.coe_le_coe.mp hle)]
        exact hr i
      · rw [bonsangueDist_apply]
        split_ifs
        · exact le_of_not_gt hi
        · exact hr i
    · by_cases hw : x i < w
      · have hA_le : ∀ a ∈ A, a ≤ max (x i : ℝ) (s i) := by
          rintro _ ⟨j, rfl, hj⟩
          by_cases hji : x j ≤ x i
          · exact (NNReal.coe_le_coe.mpr hji).trans (le_max_left _ _)
          · have hlt : x i < x j := lt_of_not_ge hji
            have hcomp := hcompat j i
            rw [bonsangueDist_eq_of_lt hlt] at hcomp
            rcases le_max_iff.mp hcomp with h1 | h2
            · exact False.elim (hj.not_ge h1)
            · exact h2.trans (le_max_right _ _)
        have hw_le : (w : ℝ) ≤ max (x i : ℝ) (s i) := csSup_le ⟨(x i₀ : ℝ), i₀, rfl, hi₀⟩ hA_le
        have hws : (w : ℝ) ≤ s i := by
          rcases le_max_iff.mp hw_le with hle | hle
          · exact False.elim ((NNReal.coe_lt_coe.mpr hw).not_ge hle)
          · exact hle
        rw [bonsangueDist_eq_of_lt hw]
        exact hws
      · rw [bonsangueDist_eq_zero_of_le (le_of_not_gt hw)]
        exact hs i
  · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
    refine ⟨?_, ?_⟩
    · have hi : ¬ r i < (x i : ℝ) := fun hlt ↦ hA ⟨(x i : ℝ), i, rfl, hlt⟩
      rw [bonsangueDist_apply]
      split_ifs
      · exact le_of_not_gt hi
      · exact hr i
    · rw [bonsangueDist_eq_zero_of_le (x i).val_nonneg]
      exact hs i

/-- Bonsangue's space $(\mathbb{R}_{\ge 0}, n)$ is bicomplete. -/
theorem isBicomplete_bonsangueDist : IsBicomplete bonsangueDist :=
  isQSphericallyComplete_bonsangueDist.isBicomplete

/-- Bonsangue's distance is not a weak metric ($n(0, 1) = 0$ with $0 \ne 1$). -/
theorem not_isWeakMetric_bonsangueDist : ¬ IsWeakMetric bonsangueDist := fun h ↦ by
  have h01 : bonsangueDist 0 1 = 0 := bonsangueDist_eq_zero_of_le (by norm_num)
  exact zero_ne_one (h.eq_of_eq_zero h01)

end Bonsangue

end PaperLib.Metric
