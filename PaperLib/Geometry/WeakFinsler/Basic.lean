module

public import PaperLib.Topology.MetricSpace.WeakMetric

/-!
# Extended Weak Metrics, Balls, and Geodesics

This module develops extended ($\mathbb{R}_{\ge 0}^\infty$-valued) weak metrics
(`Metric.IsWeakEMetric`), i.e., oriented extended pseudometrics without symmetry or separation
assumptions, together with their symmetry, finiteness, and strong/weak separation properties;
bridges to `QuasiUniformity.IsQuasiPseudometric`, `Metric.IsWeakMetric`, `Metric.symmetrizeDist`,
and `PseudoEMetricSpace`; forward and backward open balls, closed balls, and spheres in both
$\mathbb{R}_{\ge 0}^\infty$-valued and $\mathbb{R}$-valued settings; weak-metric geodesics,
geodesic segments, and geodesically convex sets; and concrete positive and negative witnesses
including the Lawvere extended metric on $\mathbb{R}$, the discrete $\top$-off-diagonal extended
metric on `Bool`, and the zero extended metric on `Bool`.

## Main declarations

- `Metric.IsWeakEMetric`, `Metric.dualEDist`, `Metric.IsWeakEMetric.dual`,
  `Metric.IsWeakEMetric.pullback`, `Metric.isWeakEMetric_edist`,
  `Metric.isWeakEMetric_ofReal_of_isQuasiPseudometric`,
  `Metric.IsWeakEMetric.toReal_isQuasiPseudometric`: extended weak metrics, duality, pullback along
  arbitrary maps, `edist` specialization, and bridges between $\mathbb{R}_{\ge 0}^\infty$-valued
  weak metrics and $\mathbb{R}$-valued quasi-pseudometrics.
- `Metric.IsWeakEMetric.IsSymmetric`, `Metric.IsWeakEMetric.IsFinite`,
  `Metric.IsWeakEMetric.IsStronglySeparating`, `Metric.IsWeakEMetric.IsWeaklySeparating`,
  `Metric.isWeakMetric_toReal_of_isStronglySeparating`,
  `Metric.isWeakMetric_symmetrizeDist_toReal_of_isWeaklySeparating`: symmetry, finiteness, strong
  and weak point separation, their equivalence under symmetry, and bridges to
  `Metric.IsWeakMetric`.
- `Metric.forwardOpenEBall`, `Metric.backwardOpenEBall`, `Metric.forwardClosedEBall`,
  `Metric.backwardClosedEBall`, `Metric.forwardESphere`, `Metric.backwardESphere`,
  `Metric.backwardOpenBall`, `Metric.forwardSphere`, `Metric.backwardSphere`: forward and backward
  extended balls and spheres and real-valued backward open balls and spheres complementing
  `QuasiUniformity.forwardOpenBall` and `QuasiUniformity.forwardClosedBall`.
- `Metric.IsWeakGeodesicOn`, `Metric.IsWeakGeodesicSegment`, `Metric.IsWeakGeodesicallyConvex`,
  `Metric.isWeakGeodesicOn_ofReal_iff`, `Metric.isWeakGeodesicSegment_ofReal_iff`,
  `Metric.isWeakGeodesicallyConvex_ofReal_iff`: weak-metric geodesics, oriented geodesic segments,
  geodesically convex sets, reparametrization and restriction closure, intersection stability, and
  equivalence with real-valued weak-metric geodesics via `ENNReal.ofReal`.
- `Metric.lawvereEDist`, `Metric.discreteTopBoolEDist`, `Metric.zeroBoolEDist`: Lawvere metric on
  $\mathbb{R}$ (finite, asymmetric, weakly separating, not strongly separating, with monotone maps
  as geodesics), discrete $\top$-off-diagonal metric on `Bool` (symmetric, strongly separating, not
  finite), and zero metric on `Bool` (symmetric, finite, not weakly separating).

## References

* Athanase Papadopoulos, Marc Troyanov, *Weak Finsler Strutures and the Funk Metric*,
  arXiv:0804.0705 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Metric

/-! ### 1. Extended Weak Metrics, Duality, Pullbacks, and Quasi-Pseudometric Bridges -/

section ExtendedWeakMetrics

variable {X Y : Type*}

/-- An extended-real binary function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ is an
*extended weak metric* on $X$ if it vanishes on the diagonal ($\delta(x, x) = 0$) and satisfies the
oriented triangle inequality $\delta(x, z) \le \delta(x, y) + \delta(y, z)$ for all
$x, y, z \in X$. -/
def IsWeakEMetric {X : Type*} (δ : X → X → ℝ≥0∞) : Prop :=
  (∀ x, δ x x = 0) ∧ (∀ x y z, δ x z ≤ δ x y + δ y z)

lemma isWeakEMetric_def (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric δ = ((∀ x, δ x x = 0) ∧ (∀ x y z, δ x z ≤ δ x y + δ y z)) := rfl

@[simp, grind =]
lemma isWeakEMetric_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric δ ↔ (∀ x, δ x x = 0) ∧ (∀ x y z, δ x z ≤ δ x y + δ y z) := Iff.rfl

/-- Diagonal vanishing $\delta(x, x) = 0$ for an extended weak metric $\delta$. -/
lemma IsWeakEMetric.self {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) (x : X) : δ x x = 0 :=
  hδ.1 x

/-- Oriented triangle inequality $\delta(x, z) \le \delta(x, y) + \delta(y, z)$ for an extended
weak metric $\delta$. -/
lemma IsWeakEMetric.triangle {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) (x y z : X) :
    δ x z ≤ δ x y + δ y z :=
  hδ.2 x y z

/-- Four-point oriented triangle inequality for an extended weak metric. -/
theorem IsWeakEMetric.triangle4 {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) (x y z w : X) :
    δ x w ≤ δ x y + δ y z + δ z w :=
  (hδ.triangle x z w).trans (add_le_add_left (hδ.triangle x y z) (δ z w))

/-- The dual (reverse) extended function $\delta^{\mathrm{op}}(x, y) = \delta(y, x)$ of
$\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$. -/
def dualEDist (δ : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := δ y x

lemma dualEDist_def (δ : X → X → ℝ≥0∞) :
    dualEDist δ = fun x y ↦ δ y x := rfl

@[simp, grind =]
lemma dualEDist_apply (δ : X → X → ℝ≥0∞) (x y : X) :
    dualEDist δ x y = δ y x := rfl

@[simp, grind =]
lemma dualEDist_dualEDist (δ : X → X → ℝ≥0∞) :
    dualEDist (dualEDist δ) = δ := rfl

/-- If $\delta$ is an extended weak metric, so is its dual $\delta^{\mathrm{op}}(x, y) =
\delta(y, x)$. -/
theorem IsWeakEMetric.dual {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    IsWeakEMetric (dualEDist δ) :=
  ⟨hδ.self, fun x y z ↦ by simpa only [dualEDist_apply, add_comm] using hδ.triangle z y x⟩

/-- The dual function $\delta^{\mathrm{op}}(x, y) = \delta(y, x)$ is an extended weak metric if and
only if $\delta$ is an extended weak metric. -/
@[grind =]
theorem isWeakEMetric_dual_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric (dualEDist δ) ↔ IsWeakEMetric δ :=
  ⟨fun hδ ↦ dualEDist_dualEDist δ ▸ hδ.dual, IsWeakEMetric.dual⟩

/-- Pulling back an extended weak metric $\delta$ on $X$ along an arbitrary map $f : Y \to X$
yields an extended weak metric on $Y$. -/
theorem IsWeakEMetric.pullback {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) (f : Y → X) :
    IsWeakEMetric (fun x y ↦ δ (f x) (f y)) :=
  ⟨fun x ↦ hδ.self (f x), fun x y z ↦ hδ.triangle (f x) (f y) (f z)⟩

variable (X) in
/-- On any extended pseudometric space $X$, `edist` is an extended weak metric. -/
theorem isWeakEMetric_edist [PseudoEMetricSpace X] : IsWeakEMetric (edist : X → X → ℝ≥0∞) :=
  ⟨edist_self, edist_triangle⟩

/-- Composing any real-valued quasi-pseudometric $d : X \to X \to \mathbb{R}$ with `ENNReal.ofReal`
produces an extended weak metric. -/
theorem isWeakEMetric_ofReal_of_isQuasiPseudometric {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) :
    IsWeakEMetric (fun x y ↦ ENNReal.ofReal (d x y)) := by
  refine ⟨fun x ↦ by simp [hd.isPremetric.self x], fun x y z ↦ ?_⟩
  rw [← ENNReal.ofReal_add (hd.isPremetric.nonneg x y) (hd.isPremetric.nonneg y z)]
  exact ENNReal.ofReal_le_ofReal (hd.triangle x y z)

/-- Every real-valued weak metric $d : X \to X \to \mathbb{R}$ induces an extended weak metric via
`ENNReal.ofReal`. -/
theorem IsWeakMetric.isWeakEMetric_ofReal {d : X → X → ℝ} (hd : IsWeakMetric d) :
    IsWeakEMetric (fun x y ↦ ENNReal.ofReal (d x y)) :=
  isWeakEMetric_ofReal_of_isQuasiPseudometric hd.isQuasiPseudometric

end ExtendedWeakMetrics

/-! ### 2. Symmetry, Finiteness, Separation, and Weak-Metric Bridges -/

section SymmetryFinitenessSeparation

variable {X : Type*}

/-- An extended function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ is *symmetric* if
$\delta(x, y) = \delta(y, x)$ for all $x, y \in X$. -/
def IsWeakEMetric.IsSymmetric (δ : X → X → ℝ≥0∞) : Prop :=
  ∀ x y, δ x y = δ y x

lemma IsWeakEMetric.isSymmetric_def (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsSymmetric δ = (∀ x y, δ x y = δ y x) := rfl

@[simp, grind =]
lemma IsWeakEMetric.isSymmetric_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsSymmetric δ ↔ ∀ x y, δ x y = δ y x := Iff.rfl

/-- Symmetry of $\delta$ is equivalent to $\delta^{\mathrm{op}} = \delta$. -/
theorem IsWeakEMetric.isSymmetric_iff_dual_eq {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsSymmetric δ ↔ dualEDist δ = δ :=
  ⟨fun h ↦ funext fun x ↦ funext fun y ↦ h y x,
    fun h x y ↦ (congr_fun (congr_fun h x) y).symm⟩

@[grind =]
lemma IsWeakEMetric.isSymmetric_dual_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsSymmetric (dualEDist δ) ↔ IsWeakEMetric.IsSymmetric δ :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

variable (X) in
/-- On any extended pseudometric space $X$, `edist` is symmetric. -/
theorem isSymmetric_edist [PseudoEMetricSpace X] :
    IsWeakEMetric.IsSymmetric (edist : X → X → ℝ≥0∞) := edist_comm

/-- An extended function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ is *finite* if
$\delta(x, y) < \top$ for all $x, y \in X$. -/
def IsWeakEMetric.IsFinite (δ : X → X → ℝ≥0∞) : Prop :=
  ∀ x y, δ x y < ⊤

lemma IsWeakEMetric.isFinite_def (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsFinite δ = (∀ x y, δ x y < ⊤) := rfl

@[simp, grind =]
lemma IsWeakEMetric.isFinite_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsFinite δ ↔ ∀ x y, δ x y < ⊤ := Iff.rfl

/-- Pointwise non-top witness $\delta(x, y) \ne \top$ from `IsWeakEMetric.IsFinite`. -/
lemma IsWeakEMetric.IsFinite.ne_top {δ : X → X → ℝ≥0∞} (hfin : IsWeakEMetric.IsFinite δ)
    (x y : X) : δ x y ≠ ⊤ :=
  (hfin x y).ne

@[grind =]
lemma IsWeakEMetric.isFinite_dual_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsFinite (dualEDist δ) ↔ IsWeakEMetric.IsFinite δ :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Any function obtained via `ENNReal.ofReal` is everywhere finite. -/
theorem isFinite_ofReal (d : X → X → ℝ) :
    IsWeakEMetric.IsFinite (fun x y ↦ ENNReal.ofReal (d x y)) :=
  fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Applying `ENNReal.toReal` pointwise to a finite extended weak metric yields a real-valued
quasi-pseudometric, and `QuasiUniformity.dualPremetric` commutes with `toReal`. -/
theorem IsWeakEMetric.toReal_isQuasiPseudometric {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (hfin : IsWeakEMetric.IsFinite δ) :
    QuasiUniformity.IsQuasiPseudometric (fun x y ↦ (δ x y).toReal) := by
  refine ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ by simp [hδ.self x]⟩, fun x y z ↦ ?_⟩
  rw [← ENNReal.toReal_add (hfin.ne_top x y) (hfin.ne_top y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin.ne_top x y, hfin.ne_top y z⟩)
    (hδ.triangle x y z)

/-- Recovering a finite extended weak metric from its `ENNReal.toReal` quasi-pseudometric via
`ENNReal.ofReal`. -/
theorem IsWeakEMetric.IsFinite.ofReal_toReal {δ : X → X → ℝ≥0∞}
    (hfin : IsWeakEMetric.IsFinite δ) (x y : X) :
    ENNReal.ofReal (δ x y).toReal = δ x y :=
  ENNReal.ofReal_toReal (hfin.ne_top x y)

/-- Dual compatibility between `Metric.dualEDist` and `QuasiUniformity.dualPremetric` under
`ENNReal.toReal`. -/
theorem toReal_dualEDist_eq_dualPremetric (δ : X → X → ℝ≥0∞) :
    (fun x y ↦ (dualEDist δ x y).toReal) =
      QuasiUniformity.dualPremetric (fun x y ↦ (δ x y).toReal) := rfl

/-- Dual compatibility between `QuasiUniformity.dualPremetric` and `Metric.dualEDist` under
`ENNReal.ofReal`. -/
theorem ofReal_dualPremetric_eq_dualEDist (d : X → X → ℝ) :
    (fun x y ↦ ENNReal.ofReal (QuasiUniformity.dualPremetric d x y)) =
      dualEDist (fun x y ↦ ENNReal.ofReal (d x y)) := rfl

/-- An extended function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ is *strongly separating*
if $\min(\delta(x, y), \delta(y, x)) = 0 \iff x = y$ for all $x, y \in X$. -/
def IsWeakEMetric.IsStronglySeparating (δ : X → X → ℝ≥0∞) : Prop :=
  ∀ ⦃x y⦄, min (δ x y) (δ y x) = 0 ↔ x = y

lemma IsWeakEMetric.isStronglySeparating_def (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsStronglySeparating δ = (∀ ⦃x y⦄, min (δ x y) (δ y x) = 0 ↔ x = y) := rfl

@[simp, grind =]
lemma IsWeakEMetric.isStronglySeparating_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsStronglySeparating δ ↔ ∀ ⦃x y⦄, min (δ x y) (δ y x) = 0 ↔ x = y := Iff.rfl

/-- Under `IsStronglySeparating`, $\delta(x, y) = 0$ implies $x = y$. -/
theorem IsWeakEMetric.IsStronglySeparating.eq_of_eq_zero {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsStronglySeparating δ) {x y : X} (h : δ x y = 0) : x = y :=
  (hsep).mp (min_eq_bot.mpr (Or.inl h))

/-- Under `IsStronglySeparating`, $\delta(x, y) = 0 \iff x = y$. -/
theorem IsWeakEMetric.IsStronglySeparating.eq_zero_iff {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsStronglySeparating δ) {x y : X} : δ x y = 0 ↔ x = y := by
  refine ⟨hsep.eq_of_eq_zero, ?_⟩
  rintro rfl
  have h0 : min (δ x x) (δ x x) = 0 := hsep.mpr rfl
  simpa using h0

/-- Criterion for `IsStronglySeparating` on an extended weak metric: one-sided vanishing
$\delta(x, y) = 0 \implies x = y$ suffices because $\delta(x, x) = 0$. -/
theorem IsWeakEMetric.isStronglySeparating_iff_eq_of_eq_zero {δ : X → X → ℝ≥0∞}
    (hδ : IsWeakEMetric δ) :
    IsWeakEMetric.IsStronglySeparating δ ↔ ∀ ⦃x y⦄, δ x y = 0 → x = y := by
  refine ⟨fun hsep _ _ h ↦ hsep.eq_of_eq_zero h, fun h x y ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · rcases min_eq_iff.mp hmin with ⟨hxy, _⟩ | ⟨hyx, _⟩
    · exact h hxy
    · exact (h hyx).symm
  · rintro rfl
    simp [hδ.self x]

@[grind =]
lemma IsWeakEMetric.isStronglySeparating_dual_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsStronglySeparating (dualEDist δ) ↔
      IsWeakEMetric.IsStronglySeparating δ := by
  simp only [IsWeakEMetric.isStronglySeparating_iff, dualEDist_apply]
  exact forall₂_congr fun x y ↦ by rw [min_comm]

/-- An extended function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ is *weakly separating* if
$\max(\delta(x, y), \delta(y, x)) = 0 \iff x = y$ for all $x, y \in X$. -/
def IsWeakEMetric.IsWeaklySeparating (δ : X → X → ℝ≥0∞) : Prop :=
  ∀ ⦃x y⦄, max (δ x y) (δ y x) = 0 ↔ x = y

lemma IsWeakEMetric.isWeaklySeparating_def (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsWeaklySeparating δ = (∀ ⦃x y⦄, max (δ x y) (δ y x) = 0 ↔ x = y) := rfl

@[simp, grind =]
lemma IsWeakEMetric.isWeaklySeparating_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsWeaklySeparating δ ↔ ∀ ⦃x y⦄, max (δ x y) (δ y x) = 0 ↔ x = y := Iff.rfl

/-- Under `IsWeaklySeparating`, joint vanishing $\delta(x, y) = 0$ and $\delta(y, x) = 0$ implies
$x = y$. -/
theorem IsWeakEMetric.IsWeaklySeparating.eq_of_eq_zero_of_eq_zero {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsWeaklySeparating δ) {x y : X} (hxy : δ x y = 0) (hyx : δ y x = 0) :
    x = y :=
  hsep.mp (by simp [hxy, hyx])

/-- Criterion for `IsWeaklySeparating` on an extended weak metric: antisymmetry of the zero-distance
relation ($\delta(x, y) = 0 \wedge \delta(y, x) = 0 \implies x = y$). -/
theorem IsWeakEMetric.isWeaklySeparating_iff_eq_of_eq_zero {δ : X → X → ℝ≥0∞}
    (hδ : IsWeakEMetric δ) :
    IsWeakEMetric.IsWeaklySeparating δ ↔ ∀ ⦃x y⦄, δ x y = 0 → δ y x = 0 → x = y := by
  refine ⟨fun hsep _ _ hxy hyx ↦ hsep.eq_of_eq_zero_of_eq_zero hxy hyx,
    fun h x y ↦ ⟨fun hmax ↦ ?_, ?_⟩⟩
  · have hxy : δ x y = 0 := le_antisymm ((le_max_left _ _).trans_eq hmax) zero_le
    have hyx : δ y x = 0 := le_antisymm ((le_max_right _ _).trans_eq hmax) zero_le
    exact h hxy hyx
  · rintro rfl
    simp [hδ.self x]

@[grind =]
lemma IsWeakEMetric.isWeaklySeparating_dual_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsWeaklySeparating (dualEDist δ) ↔
      IsWeakEMetric.IsWeaklySeparating δ := by
  simp only [IsWeakEMetric.isWeaklySeparating_iff, dualEDist_apply]
  exact forall₂_congr fun x y ↦ by rw [max_comm]

/-- Strong separation implies weak separation for any
$\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$. -/
theorem IsWeakEMetric.IsStronglySeparating.isWeaklySeparating {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsStronglySeparating δ) : IsWeakEMetric.IsWeaklySeparating δ := by
  intro x y
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hmin : min (δ x y) (δ y x) = 0 :=
      le_antisymm ((min_le_max).trans_eq hmax) zero_le
    exact hsep.mp hmin
  · rintro rfl
    simp [hsep.eq_zero_iff.mpr rfl]

/-- For a symmetric extended function $\delta$, strong separation and weak separation coincide. -/
theorem IsWeakEMetric.IsSymmetric.isStronglySeparating_iff_isWeaklySeparating
    {δ : X → X → ℝ≥0∞} (hsym : IsWeakEMetric.IsSymmetric δ) :
    IsWeakEMetric.IsStronglySeparating δ ↔ IsWeakEMetric.IsWeaklySeparating δ := by
  simp only [IsWeakEMetric.isStronglySeparating_iff, IsWeakEMetric.isWeaklySeparating_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [hsym y x, min_self, max_self]

variable (X) in
/-- On any extended metric space $X$, `edist` is strongly separating. -/
theorem isStronglySeparating_edist [EMetricSpace X] :
    IsWeakEMetric.IsStronglySeparating (edist : X → X → ℝ≥0∞) := by
  intro x y
  rw [edist_comm y x, min_self, edist_eq_zero]

/-- Bridge to `Metric.IsWeakMetric`: if $\delta$ is a finite strongly separating extended weak
metric, then `(fun x y ↦ (δ x y).toReal)` is a real-valued `Metric.IsWeakMetric`. -/
theorem isWeakMetric_toReal_of_isStronglySeparating {δ : X → X → ℝ≥0∞}
    (hδ : IsWeakEMetric δ) (hfin : IsWeakEMetric.IsFinite δ)
    (hsep : IsWeakEMetric.IsStronglySeparating δ) :
    IsWeakMetric (fun x y ↦ (δ x y).toReal) := by
  refine ⟨hδ.toReal_isQuasiPseudometric hfin, fun x y hxy ↦ ?_⟩
  have hzero : δ x y = 0 :=
    (ENNReal.toReal_eq_zero_iff (δ x y)).mp hxy |>.resolve_right (hfin.ne_top x y)
  exact hsep.eq_of_eq_zero hzero

/-- Converse `ofReal` bridge: a real-valued weak metric $d$ produces a strongly separating extended
weak metric via `ENNReal.ofReal`. -/
theorem IsWeakMetric.isStronglySeparating_ofReal {d : X → X → ℝ} (hd : IsWeakMetric d) :
    IsWeakEMetric.IsStronglySeparating (fun x y ↦ ENNReal.ofReal (d x y)) := by
  rw [hd.isWeakEMetric_ofReal.isStronglySeparating_iff_eq_of_eq_zero]
  intro x y hxy
  exact hd.eq_of_eq_zero (le_antisymm (ENNReal.ofReal_eq_zero.mp hxy) (hd.nonneg x y))

/-- Bridge to `Metric.IsWeakMetric` via symmetrization: if $\delta$ is a finite weakly separating
extended weak metric, then the symmetrization `Metric.symmetrizeDist (fun x y ↦ (δ x y).toReal)` is
a real-valued `Metric.IsWeakMetric` (and hence defines a canonical `MetricSpace` via
`Metric.symmetrizeMetricSpace`). -/
theorem isWeakMetric_symmetrizeDist_toReal_of_isWeaklySeparating {δ : X → X → ℝ≥0∞}
    (hδ : IsWeakEMetric δ) (hfin : IsWeakEMetric.IsFinite δ)
    (hsep : IsWeakEMetric.IsWeaklySeparating δ) :
    IsWeakMetric (symmetrizeDist (fun x y ↦ (δ x y).toReal)) := by
  refine ⟨isQuasiPseudometric_symmetrizeDist (hδ.toReal_isQuasiPseudometric hfin),
    fun x y hxy ↦ ?_⟩
  rw [symmetrizeDist_apply] at hxy
  have hxy_le : (δ x y).toReal ≤ 0 := (le_max_left _ _).trans_eq hxy
  have hyx_le : (δ y x).toReal ≤ 0 := (le_max_right _ _).trans_eq hxy
  have hxy0 : (δ x y).toReal = 0 := le_antisymm hxy_le ENNReal.toReal_nonneg
  have hyx0 : (δ y x).toReal = 0 := le_antisymm hyx_le ENNReal.toReal_nonneg
  have hdxy : δ x y = 0 :=
    (ENNReal.toReal_eq_zero_iff (δ x y)).mp hxy0 |>.resolve_right (hfin.ne_top x y)
  have hdyx : δ y x = 0 :=
    (ENNReal.toReal_eq_zero_iff (δ y x)).mp hyx0 |>.resolve_right (hfin.ne_top y x)
  exact hsep.eq_of_eq_zero_of_eq_zero hdxy hdyx

end SymmetryFinitenessSeparation

/-! ### 3. Forward and Backward Open Balls, Closed Balls, and Spheres -/

section BallsAndSpheres

variable {X : Type*}

/-- Forward (right) extended open ball $B^+_\delta(x, r) = \{y \in X \mid \delta(x, y) < r\}$. -/
def forwardOpenEBall (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ x y < r}

lemma forwardOpenEBall_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardOpenEBall δ x r = {y : X | δ x y < r} := rfl

@[simp, grind =]
lemma mem_forwardOpenEBall {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ forwardOpenEBall δ x r ↔ δ x y < r := Iff.rfl

/-- Backward (left) extended open ball $B^-_\delta(x, r) = \{y \in X \mid \delta(y, x) < r\}$. -/
def backwardOpenEBall (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ y x < r}

lemma backwardOpenEBall_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardOpenEBall δ x r = {y : X | δ y x < r} := rfl

@[simp, grind =]
lemma mem_backwardOpenEBall {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ backwardOpenEBall δ x r ↔ δ y x < r := Iff.rfl

/-- Forward (right) extended closed ball
$\overline{B}^+_\delta(x, r) = \{y \in X \mid \delta(x, y) \le r\}$. -/
def forwardClosedEBall (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ x y ≤ r}

lemma forwardClosedEBall_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardClosedEBall δ x r = {y : X | δ x y ≤ r} := rfl

@[simp, grind =]
lemma mem_forwardClosedEBall {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ forwardClosedEBall δ x r ↔ δ x y ≤ r := Iff.rfl

/-- Backward (left) extended closed ball
$\overline{B}^-_\delta(x, r) = \{y \in X \mid \delta(y, x) \le r\}$. -/
def backwardClosedEBall (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ y x ≤ r}

lemma backwardClosedEBall_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardClosedEBall δ x r = {y : X | δ y x ≤ r} := rfl

@[simp, grind =]
lemma mem_backwardClosedEBall {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ backwardClosedEBall δ x r ↔ δ y x ≤ r := Iff.rfl

/-- Forward (right) extended sphere $S^+_\delta(x, r) = \{y \in X \mid \delta(x, y) = r\}$. -/
def forwardESphere (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ x y = r}

lemma forwardESphere_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardESphere δ x r = {y : X | δ x y = r} := rfl

@[simp, grind =]
lemma mem_forwardESphere {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ forwardESphere δ x r ↔ δ x y = r := Iff.rfl

/-- Backward (left) extended sphere $S^-_\delta(x, r) = \{y \in X \mid \delta(y, x) = r\}$. -/
def backwardESphere (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | δ y x = r}

lemma backwardESphere_def (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardESphere δ x r = {y : X | δ y x = r} := rfl

@[simp, grind =]
lemma mem_backwardESphere {δ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ backwardESphere δ x r ↔ δ y x = r := Iff.rfl

/-- Real-valued backward (left) open ball $B^-_d(x, r) = \{y \in X \mid d(y, x) < r\}$,
complementing `QuasiUniformity.forwardOpenBall`. -/
def backwardOpenBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y : X | d y x < r}

lemma backwardOpenBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardOpenBall d x r = {y : X | d y x < r} := rfl

@[simp, grind =]
lemma mem_backwardOpenBall {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ backwardOpenBall d x r ↔ d y x < r := Iff.rfl

/-- Real-valued forward (right) sphere $S^+_d(x, r) = \{y \in X \mid d(x, y) = r\}$. -/
def forwardSphere (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y : X | d x y = r}

lemma forwardSphere_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    forwardSphere d x r = {y : X | d x y = r} := rfl

@[simp, grind =]
lemma mem_forwardSphere {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ forwardSphere d x r ↔ d x y = r := Iff.rfl

/-- Real-valued backward (left) sphere $S^-_d(x, r) = \{y \in X \mid d(y, x) = r\}$. -/
def backwardSphere (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y : X | d y x = r}

lemma backwardSphere_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardSphere d x r = {y : X | d y x = r} := rfl

@[simp, grind =]
lemma mem_backwardSphere {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ backwardSphere d x r ↔ d y x = r := Iff.rfl

/-- Duality swaps forward and backward extended open balls. -/
@[simp, grind =]
theorem forwardOpenEBall_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardOpenEBall (dualEDist δ) x r = backwardOpenEBall δ x r := rfl

@[simp, grind =]
theorem backwardOpenEBall_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardOpenEBall (dualEDist δ) x r = forwardOpenEBall δ x r := rfl

/-- Duality swaps forward and backward extended closed balls. -/
@[simp, grind =]
theorem forwardClosedEBall_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardClosedEBall (dualEDist δ) x r = backwardClosedEBall δ x r := rfl

@[simp, grind =]
theorem backwardClosedEBall_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardClosedEBall (dualEDist δ) x r = forwardClosedEBall δ x r := rfl

/-- Duality swaps forward and backward extended spheres. -/
@[simp, grind =]
theorem forwardESphere_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardESphere (dualEDist δ) x r = backwardESphere δ x r := rfl

@[simp, grind =]
theorem backwardESphere_dualEDist (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardESphere (dualEDist δ) x r = forwardESphere δ x r := rfl

/-- Duality swaps `QuasiUniformity.forwardOpenBall` and `Metric.backwardOpenBall`. -/
@[simp, grind =]
theorem forwardOpenBall_dualPremetric (d : X → X → ℝ) (x : X) (r : ℝ) :
    QuasiUniformity.forwardOpenBall (QuasiUniformity.dualPremetric d) x r =
      backwardOpenBall d x r := rfl

@[simp, grind =]
theorem backwardOpenBall_dualPremetric (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardOpenBall (QuasiUniformity.dualPremetric d) x r =
      QuasiUniformity.forwardOpenBall d x r := rfl

/-- Duality swaps `Metric.forwardSphere` and `Metric.backwardSphere`. -/
@[simp, grind =]
theorem forwardSphere_dualPremetric (d : X → X → ℝ) (x : X) (r : ℝ) :
    forwardSphere (QuasiUniformity.dualPremetric d) x r = backwardSphere d x r := rfl

@[simp, grind =]
theorem backwardSphere_dualPremetric (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardSphere (QuasiUniformity.dualPremetric d) x r = forwardSphere d x r := rfl

/-- On any pseudometric space $X$, `backwardOpenBall dist` coincides with `Metric.ball`. -/
@[simp, grind =]
theorem backwardOpenBall_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    backwardOpenBall (dist : X → X → ℝ) x r = Metric.ball x r := rfl

/-- On any pseudometric space $X$, `forwardSphere dist` coincides with `Metric.sphere`. -/
@[simp, grind =]
theorem forwardSphere_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    forwardSphere (dist : X → X → ℝ) x r = Metric.sphere x r := by
  ext y; simp [Metric.mem_sphere, dist_comm]

/-- On any pseudometric space $X$, `backwardSphere dist` coincides with `Metric.sphere`. -/
@[simp, grind =]
theorem backwardSphere_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    backwardSphere (dist : X → X → ℝ) x r = Metric.sphere x r := rfl

/-- On any extended pseudometric space $X$, `backwardOpenEBall edist` coincides with
`Metric.eball`. -/
@[simp, grind =]
theorem backwardOpenEBall_edist [PseudoEMetricSpace X] (x : X) (r : ℝ≥0∞) :
    backwardOpenEBall (edist : X → X → ℝ≥0∞) x r = Metric.eball x r := rfl

/-- On any extended pseudometric space $X$, `forwardOpenEBall edist` coincides with
`Metric.eball`. -/
@[simp, grind =]
theorem forwardOpenEBall_edist [PseudoEMetricSpace X] (x : X) (r : ℝ≥0∞) :
    forwardOpenEBall (edist : X → X → ℝ≥0∞) x r = Metric.eball x r := by
  ext y; simp [Metric.mem_eball, edist_comm]

/-- On any extended pseudometric space $X$, `backwardClosedEBall edist` coincides with
`Metric.closedEBall`. -/
@[simp, grind =]
theorem backwardClosedEBall_edist [PseudoEMetricSpace X] (x : X) (r : ℝ≥0∞) :
    backwardClosedEBall (edist : X → X → ℝ≥0∞) x r = Metric.closedEBall x r := rfl

/-- On any extended pseudometric space $X$, `forwardClosedEBall edist` coincides with
`Metric.closedEBall`. -/
@[simp, grind =]
theorem forwardClosedEBall_edist [PseudoEMetricSpace X] (x : X) (r : ℝ≥0∞) :
    forwardClosedEBall (edist : X → X → ℝ≥0∞) x r = Metric.closedEBall x r := by
  ext y; simp [Metric.mem_closedEBall, edist_comm]

/-- Radius-zero forward extended open ball is always empty. -/
@[simp, grind =]
theorem forwardOpenEBall_zero (δ : X → X → ℝ≥0∞) (x : X) :
    forwardOpenEBall δ x 0 = ∅ := by
  ext y; simp

/-- Radius-zero backward extended open ball is always empty. -/
@[simp, grind =]
theorem backwardOpenEBall_zero (δ : X → X → ℝ≥0∞) (x : X) :
    backwardOpenEBall δ x 0 = ∅ := by
  ext y; simp

/-- Radius-$\top$ forward extended closed ball is the whole space $X$. -/
@[simp, grind =]
theorem forwardClosedEBall_top (δ : X → X → ℝ≥0∞) (x : X) :
    forwardClosedEBall δ x ⊤ = Set.univ := by
  ext y; simp

/-- Radius-$\top$ backward extended closed ball is the whole space $X$. -/
@[simp, grind =]
theorem backwardClosedEBall_top (δ : X → X → ℝ≥0∞) (x : X) :
    backwardClosedEBall δ x ⊤ = Set.univ := by
  ext y; simp

/-- Self-membership in `forwardOpenEBall` for positive radius $r > 0$. -/
theorem IsWeakEMetric.self_mem_forwardOpenEBall {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) {r : ℝ≥0∞} (hr : 0 < r) : x ∈ forwardOpenEBall δ x r := by
  simpa [hδ.self x] using hr

/-- Self-membership in `backwardOpenEBall` for positive radius $r > 0$. -/
theorem IsWeakEMetric.self_mem_backwardOpenEBall {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) {r : ℝ≥0∞} (hr : 0 < r) : x ∈ backwardOpenEBall δ x r := by
  simpa [hδ.self x] using hr

/-- Self-membership in `forwardClosedEBall` for any radius $r \in \mathbb{R}_{\ge 0}^\infty$. -/
theorem IsWeakEMetric.self_mem_forwardClosedEBall {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) (r : ℝ≥0∞) : x ∈ forwardClosedEBall δ x r := by
  simp [hδ.self x]

/-- Self-membership in `backwardClosedEBall` for any radius $r \in \mathbb{R}_{\ge 0}^\infty$. -/
theorem IsWeakEMetric.self_mem_backwardClosedEBall {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) (r : ℝ≥0∞) : x ∈ backwardClosedEBall δ x r := by
  simp [hδ.self x]

/-- Self-membership in `forwardESphere` at radius $0$. -/
theorem IsWeakEMetric.self_mem_forwardESphere_zero {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) : x ∈ forwardESphere δ x 0 :=
  hδ.self x

/-- Self-membership in `backwardESphere` at radius $0$. -/
theorem IsWeakEMetric.self_mem_backwardESphere_zero {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) : x ∈ backwardESphere δ x 0 :=
  hδ.self x

/-- Decomposition of the forward extended closed ball into the open ball and sphere. -/
theorem forwardOpenEBall_union_forwardESphere (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardOpenEBall δ x r ∪ forwardESphere δ x r = forwardClosedEBall δ x r := by
  ext y; simp [le_iff_lt_or_eq]

/-- Decomposition of the backward extended closed ball into the open ball and sphere. -/
theorem backwardOpenEBall_union_backwardESphere (δ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardOpenEBall δ x r ∪ backwardESphere δ x r = backwardClosedEBall δ x r := by
  ext y; simp [le_iff_lt_or_eq]

/-- For a premetric $d : X \to X \to \mathbb{R}$, `backwardOpenBall d x r` is empty whenever
$r \le 0$ (and in particular at $r = 0$). -/
theorem backwardOpenBall_eq_empty_of_nonpos {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (x : X) {r : ℝ} (hr : r ≤ 0) : backwardOpenBall d x r = ∅ := by
  ext y
  simp only [mem_backwardOpenBall, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (hd.nonneg y x)

/-- At $r = 0$, `backwardOpenBall d x 0 = ∅` for any premetric $d$. -/
theorem backwardOpenBall_zero {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d) (x : X) :
    backwardOpenBall d x 0 = ∅ :=
  backwardOpenBall_eq_empty_of_nonpos hd x le_rfl

/-- At $r = 0$, `QuasiUniformity.forwardOpenBall d x 0 = ∅` for any premetric $d$. -/
theorem forwardOpenBall_zero {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d) (x : X) :
    QuasiUniformity.forwardOpenBall d x 0 = ∅ := by
  ext y
  simp only [QuasiUniformity.mem_forwardOpenBall, mem_empty_iff_false, iff_false, not_lt]
  exact hd.nonneg x y

/-- Self-membership in `backwardOpenBall` for a premetric $d$ and $r > 0$. -/
theorem self_mem_backwardOpenBall {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (x : X) {r : ℝ} (hr : 0 < r) : x ∈ backwardOpenBall d x r := by
  simpa [hd.self x] using hr

/-- Self-membership in `forwardSphere` at $r = 0$ for a premetric $d$. -/
theorem self_mem_forwardSphere_zero {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d) (x : X) :
    x ∈ forwardSphere d x 0 :=
  hd.self x

/-- Self-membership in `backwardSphere` at $r = 0$ for a premetric $d$. -/
theorem self_mem_backwardSphere_zero {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d) (x : X) :
    x ∈ backwardSphere d x 0 :=
  hd.self x

/-- Compatibility of `forwardOpenEBall` with `QuasiUniformity.forwardOpenBall` under
`ENNReal.ofReal` for any nonnegative real function $d$. -/
theorem forwardOpenEBall_ofReal {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) (x : X) (r : ℝ) :
    forwardOpenEBall (fun u v ↦ ENNReal.ofReal (d u v)) x (ENNReal.ofReal r) =
      QuasiUniformity.forwardOpenBall d x r := by
  ext y
  simp only [mem_forwardOpenEBall, QuasiUniformity.mem_forwardOpenBall]
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos hr]
    exact ⟨fun h ↦ False.elim (not_lt_zero h),
      fun h ↦ False.elim ((hd x y).not_gt (h.trans_le hr))⟩
  · exact ENNReal.ofReal_lt_ofReal_iff hr

/-- Compatibility of `backwardOpenEBall` with `backwardOpenBall` under `ENNReal.ofReal` for any
nonnegative real function $d$. -/
theorem backwardOpenEBall_ofReal {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) (x : X) (r : ℝ) :
    backwardOpenEBall (fun u v ↦ ENNReal.ofReal (d u v)) x (ENNReal.ofReal r) =
      backwardOpenBall d x r :=
  forwardOpenEBall_ofReal (fun u v ↦ hd v u) x r

end BallsAndSpheres

/-! ### 4. Weak-Metric Geodesics, Segments, and Geodesic Convexity -/

section WeakGeodesics

variable {X : Type*}

/-- A curve $\gamma : \mathbb{R} \to X$ is a *weak geodesic on $I \subseteq \mathbb{R}$* with
respect to $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$ if oriented distances add along ordered
triples in $I$: for all $t_1, t_2, t_3 \in I$ with $t_1 \le t_2 \le t_3$,
$\delta(\gamma(t_1), \gamma(t_2)) + \delta(\gamma(t_2), \gamma(t_3)) =
\delta(\gamma(t_1), \gamma(t_3))$. -/
def IsWeakGeodesicOn (δ : X → X → ℝ≥0∞) (I : Set ℝ) (γ : ℝ → X) : Prop :=
  ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ ≤ t₂ → t₂ ≤ t₃ →
    δ (γ t₁) (γ t₂) + δ (γ t₂) (γ t₃) = δ (γ t₁) (γ t₃)

lemma isWeakGeodesicOn_def (δ : X → X → ℝ≥0∞) (I : Set ℝ) (γ : ℝ → X) :
    IsWeakGeodesicOn δ I γ =
      (∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ ≤ t₂ → t₂ ≤ t₃ →
        δ (γ t₁) (γ t₂) + δ (γ t₂) (γ t₃) = δ (γ t₁) (γ t₃)) := rfl

@[simp, grind =]
lemma isWeakGeodesicOn_iff {δ : X → X → ℝ≥0∞} {I : Set ℝ} {γ : ℝ → X} :
    IsWeakGeodesicOn δ I γ ↔
      ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ ≤ t₂ → t₂ ≤ t₃ →
        δ (γ t₁) (γ t₂) + δ (γ t₂) (γ t₃) = δ (γ t₁) (γ t₃) := Iff.rfl

/-- Restricting the parameter domain preserves `IsWeakGeodesicOn`. -/
theorem IsWeakGeodesicOn.mono {δ : X → X → ℝ≥0∞} {I J : Set ℝ} {γ : ℝ → X}
    (hγ : IsWeakGeodesicOn δ J γ) (hIJ : I ⊆ J) : IsWeakGeodesicOn δ I γ :=
  fun _ _ _ ht₁ ht₂ ht₃ h₁₂ h₂₃ ↦ hγ (hIJ ht₁) (hIJ ht₂) (hIJ ht₃) h₁₂ h₂₃

/-- Precomposing a weak geodesic on $J$ with a map $\varphi : \mathbb{R} \to \mathbb{R}$ that maps
$I$ monotonically into $J$ yields a weak geodesic on $I$. -/
theorem IsWeakGeodesicOn.comp_monotoneOn {δ : X → X → ℝ≥0∞} {I J : Set ℝ} {γ : ℝ → X}
    (hγ : IsWeakGeodesicOn δ J γ) {φ : ℝ → ℝ} (hmaps : MapsTo φ I J) (hmono : MonotoneOn φ I) :
    IsWeakGeodesicOn δ I (γ ∘ φ) :=
  fun _ _ _ ht₁ ht₂ ht₃ h₁₂ h₂₃ ↦
    hγ (hmaps ht₁) (hmaps ht₂) (hmaps ht₃) (hmono ht₁ ht₂ h₁₂) (hmono ht₂ ht₃ h₂₃)

/-- Every constant curve is a weak geodesic whenever $\delta(x, x) = 0$. -/
theorem IsWeakGeodesicOn.const {δ : X → X → ℝ≥0∞} (I : Set ℝ) {x : X} (hx : δ x x = 0) :
    IsWeakGeodesicOn δ I (fun _ ↦ x) :=
  fun _ _ _ _ _ _ _ _ ↦ by simp [hx]

/-- Every constant curve is a weak geodesic for any extended weak metric. -/
theorem IsWeakEMetric.isWeakGeodesicOn_const {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (I : Set ℝ) (x : X) : IsWeakGeodesicOn δ I (fun _ ↦ x) :=
  IsWeakGeodesicOn.const I (hδ.self x)

/-- Time-reversing a weak geodesic for $\delta$ on $I$ yields a weak geodesic for
$\delta^{\mathrm{op}}$ on $-I$. -/
theorem IsWeakGeodesicOn.dual_comp_neg {δ : X → X → ℝ≥0∞} {I : Set ℝ} {γ : ℝ → X}
    (hγ : IsWeakGeodesicOn δ I γ) :
    IsWeakGeodesicOn (dualEDist δ) ((fun t ↦ -t) ⁻¹' I) (fun t ↦ γ (-t)) := by
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  simp only [dualEDist_apply]
  rw [add_comm]
  exact hγ ht₃ ht₂ ht₁ (neg_le_neg h₂₃) (neg_le_neg h₁₂)

/-- A curve $\gamma : \mathbb{R} \to X$ is a *weak geodesic segment* from $x$ to $y$ on $[a, b]$
if $a \le b$, $\gamma(a) = x$, $\gamma(b) = y$, and $\gamma$ is a weak geodesic on $[a, b]$. -/
def IsWeakGeodesicSegment (δ : X → X → ℝ≥0∞) (γ : ℝ → X) (a b : ℝ) (x y : X) : Prop :=
  a ≤ b ∧ γ a = x ∧ γ b = y ∧ IsWeakGeodesicOn δ (Set.Icc a b) γ

lemma isWeakGeodesicSegment_def (δ : X → X → ℝ≥0∞) (γ : ℝ → X) (a b : ℝ) (x y : X) :
    IsWeakGeodesicSegment δ γ a b x y =
      (a ≤ b ∧ γ a = x ∧ γ b = y ∧ IsWeakGeodesicOn δ (Set.Icc a b) γ) := rfl

@[simp, grind =]
lemma isWeakGeodesicSegment_iff {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X} :
    IsWeakGeodesicSegment δ γ a b x y ↔
      a ≤ b ∧ γ a = x ∧ γ b = y ∧ IsWeakGeodesicOn δ (Set.Icc a b) γ := Iff.rfl

lemma IsWeakGeodesicSegment.le {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) : a ≤ b := hγ.1

lemma IsWeakGeodesicSegment.apply_left {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) : γ a = x := hγ.2.1

lemma IsWeakGeodesicSegment.apply_right {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) : γ b = y := hγ.2.2.1

lemma IsWeakGeodesicSegment.isWeakGeodesicOn {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) : IsWeakGeodesicOn δ (Set.Icc a b) γ := hγ.2.2.2

/-- Along a weak geodesic segment from $x$ to $y$ on $[a, b]$, every intermediate point
$t \in [a, b]$ satisfies $\delta(x, \gamma(t)) + \delta(\gamma(t), y) = \delta(x, y)$. -/
theorem IsWeakGeodesicSegment.edist_add_edist {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ}
    {x y : X} (hγ : IsWeakGeodesicSegment δ γ a b x y) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    δ x (γ t) + δ (γ t) y = δ x y := by
  rw [← hγ.apply_left, ← hγ.apply_right]
  exact hγ.isWeakGeodesicOn ⟨le_rfl, hγ.le⟩ ht ⟨hγ.le, le_rfl⟩ ht.1 ht.2

/-- Restricting a weak geodesic segment on $[a, b]$ to a subinterval $[c, d] \subseteq [a, b]$
produces a weak geodesic segment from $\gamma(c)$ to $\gamma(d)$. -/
theorem IsWeakGeodesicSegment.subsegment {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b c d : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsWeakGeodesicSegment δ γ c d (γ c) (γ d) :=
  ⟨hcd, rfl, rfl, hγ.isWeakGeodesicOn.mono (Set.Icc_subset_Icc hac hdb)⟩

/-- Monotone endpoint-preserving reparametrization of a weak geodesic segment. -/
theorem IsWeakGeodesicSegment.comp_monotoneOn {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b c d : ℝ}
    {x y : X} (hγ : IsWeakGeodesicSegment δ γ c d x y) {φ : ℝ → ℝ} (hab : a ≤ b)
    (hφa : φ a = c) (hφb : φ b = d) (hmono : MonotoneOn φ (Set.Icc a b)) :
    IsWeakGeodesicSegment δ (γ ∘ φ) a b x y := by
  have hmaps : MapsTo φ (Set.Icc a b) (Set.Icc c d) := fun t ht ↦
    ⟨hφa ▸ hmono ⟨le_rfl, hab⟩ ht ht.1, hφb ▸ hmono ht ⟨hab, le_rfl⟩ ht.2⟩
  exact ⟨hab, by simp [hφa, hγ.apply_left], by simp [hφb, hγ.apply_right],
    hγ.isWeakGeodesicOn.comp_monotoneOn hmaps hmono⟩

/-- Constant curve on $[a, b]$ ($a \le b$) is a weak geodesic segment from $x$ to $x$ whenever
$\delta(x, x) = 0$. -/
theorem IsWeakGeodesicSegment.const {δ : X → X → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) {x : X}
    (hx : δ x x = 0) : IsWeakGeodesicSegment δ (fun _ ↦ x) a b x x :=
  ⟨hab, rfl, rfl, IsWeakGeodesicOn.const (Set.Icc a b) hx⟩

/-- Constant curve on $[a, b]$ ($a \le b$) is a weak geodesic segment from $x$ to $x$. -/
theorem IsWeakEMetric.isWeakGeodesicSegment_const {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    {a b : ℝ} (hab : a ≤ b) (x : X) : IsWeakGeodesicSegment δ (fun _ ↦ x) a b x x :=
  IsWeakGeodesicSegment.const hab (hδ.self x)

/-- Reversing a weak geodesic segment from $x$ to $y$ on $[a, b]$ via $t \mapsto a + b - t$
gives a weak geodesic segment from $y$ to $x$ on $[a, b]$ for $\delta^{\mathrm{op}}$. -/
theorem IsWeakGeodesicSegment.dual_reverse {δ : X → X → ℝ≥0∞} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsWeakGeodesicSegment δ γ a b x y) :
    IsWeakGeodesicSegment (dualEDist δ) (fun t ↦ γ (a + b - t)) a b y x := by
  refine ⟨hγ.le, by simp [hγ.apply_right], by simp [hγ.apply_left], ?_⟩
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  simp only [dualEDist_apply]
  rw [add_comm]
  exact hγ.isWeakGeodesicOn ⟨by linarith [ht₃.2], by linarith [ht₃.1]⟩
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    (by linarith) (by linarith)

/-- A subset $Y \subseteq X$ is *weakly geodesically convex* for $\delta$ if every weak geodesic
segment $\gamma$ on $[a, b]$ with endpoints $x, y \in Y$ maps $[a, b]$ into $Y$. -/
def IsWeakGeodesicallyConvex (δ : X → X → ℝ≥0∞) (Y : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ Y → y ∈ Y → ∀ ⦃a b : ℝ⦄, ∀ ⦃γ : ℝ → X⦄,
    IsWeakGeodesicSegment δ γ a b x y → Set.MapsTo γ (Set.Icc a b) Y

lemma isWeakGeodesicallyConvex_def (δ : X → X → ℝ≥0∞) (Y : Set X) :
    IsWeakGeodesicallyConvex δ Y =
      (∀ ⦃x y : X⦄, x ∈ Y → y ∈ Y → ∀ ⦃a b : ℝ⦄, ∀ ⦃γ : ℝ → X⦄,
        IsWeakGeodesicSegment δ γ a b x y → Set.MapsTo γ (Set.Icc a b) Y) := rfl

@[simp, grind =]
lemma isWeakGeodesicallyConvex_iff {δ : X → X → ℝ≥0∞} {Y : Set X} :
    IsWeakGeodesicallyConvex δ Y ↔
      ∀ ⦃x y : X⦄, x ∈ Y → y ∈ Y → ∀ ⦃a b : ℝ⦄, ∀ ⦃γ : ℝ → X⦄,
        IsWeakGeodesicSegment δ γ a b x y → Set.MapsTo γ (Set.Icc a b) Y := Iff.rfl

/-- The empty set is weakly geodesically convex. -/
theorem isWeakGeodesicallyConvex_empty (δ : X → X → ℝ≥0∞) :
    IsWeakGeodesicallyConvex δ (∅ : Set X) :=
  fun _ _ hx ↦ False.elim hx

/-- The whole space `Set.univ` is weakly geodesically convex. -/
theorem isWeakGeodesicallyConvex_univ (δ : X → X → ℝ≥0∞) :
    IsWeakGeodesicallyConvex δ (Set.univ : Set X) :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ trivial

/-- Binary intersection of weakly geodesically convex sets is weakly geodesically convex. -/
theorem isWeakGeodesicallyConvex_inter {δ : X → X → ℝ≥0∞} {Y₁ Y₂ : Set X}
    (h₁ : IsWeakGeodesicallyConvex δ Y₁) (h₂ : IsWeakGeodesicallyConvex δ Y₂) :
    IsWeakGeodesicallyConvex δ (Y₁ ∩ Y₂) :=
  fun _ _ hx hy _ _ _ hγ _ ht ↦ ⟨h₁ hx.1 hy.1 hγ ht, h₂ hx.2 hy.2 hγ ht⟩

/-- Arbitrary intersection of weakly geodesically convex sets is weakly geodesically convex. -/
theorem isWeakGeodesicallyConvex_sInter {δ : X → X → ℝ≥0∞} {𝒮 : Set (Set X)}
    (h𝒮 : ∀ Y ∈ 𝒮, IsWeakGeodesicallyConvex δ Y) :
    IsWeakGeodesicallyConvex δ (⋂₀ 𝒮) :=
  fun _ _ hx hy _ _ _ hγ _ ht Y hY ↦ h𝒮 Y hY (hx Y hY) (hy Y hY) hγ ht

/-- Weak geodesic convexity is invariant under passing to the dual extended weak metric
$\delta^{\mathrm{op}}$. -/
@[grind =]
theorem isWeakGeodesicallyConvex_dual_iff {δ : X → X → ℝ≥0∞} {Y : Set X} :
    IsWeakGeodesicallyConvex (dualEDist δ) Y ↔ IsWeakGeodesicallyConvex δ Y := by
  have hstep : ∀ {d : X → X → ℝ≥0∞}, IsWeakGeodesicallyConvex d Y →
      IsWeakGeodesicallyConvex (dualEDist d) Y := by
    intro d hd x y hx hy a b γ hγ t ht
    have hrev := hγ.dual_reverse
    rw [dualEDist_dualEDist] at hrev
    have hmem : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hval := hd hy hx hrev hmem
    simpa only [sub_sub_cancel] using hval
  exact ⟨fun h ↦ dualEDist_dualEDist δ ▸ hstep h, hstep⟩

/-- For any nonnegative real function $d : X \to X \to \mathbb{R}$, $\gamma$ is an
`ENNReal.ofReal ∘ d`-weak geodesic on $I$ if and only if real-valued oriented distances add along
ordered triples in $I$. -/
theorem isWeakGeodesicOn_ofReal_iff {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) {I : Set ℝ}
    {γ : ℝ → X} :
    IsWeakGeodesicOn (fun x y ↦ ENNReal.ofReal (d x y)) I γ ↔
      ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ ≤ t₂ → t₂ ≤ t₃ →
        d (γ t₁) (γ t₂) + d (γ t₂) (γ t₃) = d (γ t₁) (γ t₃) := by
  simp only [isWeakGeodesicOn_iff]
  refine forall₅_congr fun t₁ t₂ t₃ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [← ENNReal.ofReal_add (hd (γ t₁) (γ t₂)) (hd (γ t₂) (γ t₃)),
    ENNReal.ofReal_eq_ofReal_iff (add_nonneg (hd (γ t₁) (γ t₂)) (hd (γ t₂) (γ t₃)))
      (hd (γ t₁) (γ t₃))]

/-- Equivalence between `IsWeakGeodesicSegment` for `ENNReal.ofReal ∘ d` and real-valued oriented
geodesic segments when $d \ge 0$. -/
theorem isWeakGeodesicSegment_ofReal_iff {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {γ : ℝ → X} {a b : ℝ} {x y : X} :
    IsWeakGeodesicSegment (fun u v ↦ ENNReal.ofReal (d u v)) γ a b x y ↔
      a ≤ b ∧ γ a = x ∧ γ b = y ∧
        ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b → t₃ ∈ Set.Icc a b →
          t₁ ≤ t₂ → t₂ ≤ t₃ → d (γ t₁) (γ t₂) + d (γ t₂) (γ t₃) = d (γ t₁) (γ t₃) := by
  rw [isWeakGeodesicSegment_iff, isWeakGeodesicOn_ofReal_iff hd]

/-- Equivalence of `IsWeakGeodesicallyConvex` for `ENNReal.ofReal ∘ d` with real-valued geodesic
convexity when $d \ge 0$. -/
theorem isWeakGeodesicallyConvex_ofReal_iff {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {Y : Set X} :
    IsWeakGeodesicallyConvex (fun u v ↦ ENNReal.ofReal (d u v)) Y ↔
      ∀ ⦃x y : X⦄, x ∈ Y → y ∈ Y → ∀ ⦃a b : ℝ⦄, ∀ ⦃γ : ℝ → X⦄,
        a ≤ b → γ a = x → γ b = y →
        (∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b → t₃ ∈ Set.Icc a b →
          t₁ ≤ t₂ → t₂ ≤ t₃ → d (γ t₁) (γ t₂) + d (γ t₂) (γ t₃) = d (γ t₁) (γ t₃)) →
        Set.MapsTo γ (Set.Icc a b) Y := by
  simp only [isWeakGeodesicallyConvex_iff, isWeakGeodesicSegment_ofReal_iff hd, and_imp]

end WeakGeodesics

/-! ### 5. Positive and Negative Witnesses: Lawvere Metric, Discrete Top, and Zero Metric -/

section Witnesses

/-- The *Lawvere extended metric* on $\mathbb{R}$, given by
$\delta_{\mathrm{Law}}(x, y) = \mathrm{ofReal}(\max(y - x, 0))$. -/
noncomputable def lawvereEDist (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (y - x) 0)

lemma lawvereEDist_def (x y : ℝ) :
    lawvereEDist x y = ENNReal.ofReal (max (y - x) 0) := rfl

@[simp, grind =]
lemma lawvereEDist_apply (x y : ℝ) :
    lawvereEDist x y = ENNReal.ofReal (max (y - x) 0) := rfl

/-- When $x \le y$, `lawvereEDist x y = ENNReal.ofReal (y - x)`. -/
theorem lawvereEDist_of_le {x y : ℝ} (hxy : x ≤ y) :
    lawvereEDist x y = ENNReal.ofReal (y - x) := by
  rw [lawvereEDist_apply, max_eq_left (sub_nonneg.mpr hxy)]

/-- When $y \le x$, `lawvereEDist x y = 0`. -/
theorem lawvereEDist_eq_zero_of_ge {x y : ℝ} (hyx : y ≤ x) :
    lawvereEDist x y = 0 := by
  rw [lawvereEDist_apply, max_eq_right (sub_nonpos.mpr hyx), ENNReal.ofReal_zero]

/-- Positive witness: `lawvereEDist` is an extended weak metric on $\mathbb{R}$. -/
theorem isWeakEMetric_lawvereEDist : IsWeakEMetric lawvereEDist :=
  isWeakEMetric_ofReal_of_isQuasiPseudometric QuasiUniformity.isQuasiPseudometric_max_sub_zero_real

/-- Positive witness: `lawvereEDist` is everywhere finite. -/
theorem isFinite_lawvereEDist : IsWeakEMetric.IsFinite lawvereEDist :=
  isFinite_ofReal (fun x y ↦ max (y - x) 0)

/-- Negative witness: `lawvereEDist` is asymmetric ($\delta_{\mathrm{Law}}(0, 1) \ne
\delta_{\mathrm{Law}}(1, 0)$). -/
theorem not_isSymmetric_lawvereEDist : ¬ IsWeakEMetric.IsSymmetric lawvereEDist := by
  intro hsym
  have h01 := hsym 0 1
  simp [lawvereEDist_apply] at h01

/-- Positive witness: `lawvereEDist` is weakly separating on $\mathbb{R}$. -/
theorem isWeaklySeparating_lawvereEDist : IsWeakEMetric.IsWeaklySeparating lawvereEDist := by
  rw [isWeakEMetric_lawvereEDist.isWeaklySeparating_iff_eq_of_eq_zero]
  intro x y hxy hyx
  simp only [lawvereEDist_apply, ENNReal.ofReal_eq_zero, max_le_iff, le_refl, and_true,
    sub_nonpos] at hxy hyx
  exact le_antisymm hyx hxy

/-- Negative witness: `lawvereEDist` is not strongly separating on $\mathbb{R}$ since
$\delta_{\mathrm{Law}}(1, 0) = 0$. -/
theorem not_isStronglySeparating_lawvereEDist :
    ¬ IsWeakEMetric.IsStronglySeparating lawvereEDist := by
  intro hsep
  have h10 : (1 : ℝ) = 0 := hsep.eq_of_eq_zero (lawvereEDist_eq_zero_of_ge zero_le_one)
  norm_num at h10

/-- Every monotone curve $\gamma : \mathbb{R} \to \mathbb{R}$ on $I \subseteq \mathbb{R}$ is a
weak geodesic for `lawvereEDist` on $I$. -/
theorem isWeakGeodesicOn_lawvereEDist_of_monotoneOn {I : Set ℝ} {γ : ℝ → ℝ}
    (hmono : MonotoneOn γ I) : IsWeakGeodesicOn lawvereEDist I γ := by
  rw [show lawvereEDist = fun x y ↦ ENNReal.ofReal (max (y - x) 0) from rfl,
    isWeakGeodesicOn_ofReal_iff (fun _ _ ↦ le_max_right _ _)]
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  have hγ₁₂ : γ t₁ ≤ γ t₂ := hmono ht₁ ht₂ h₁₂
  have hγ₂₃ : γ t₂ ≤ γ t₃ := hmono ht₂ ht₃ h₂₃
  rw [max_eq_left (sub_nonneg.mpr hγ₁₂), max_eq_left (sub_nonneg.mpr hγ₂₃),
    max_eq_left (sub_nonneg.mpr (hγ₁₂.trans hγ₂₃))]
  ring

/-- Forward open ball of `lawvereEDist` at $x$ of positive real radius $r$ is $(-\infty, x + r)$. -/
theorem forwardOpenEBall_lawvereEDist (x : ℝ) {r : ℝ} (hr : 0 < r) :
    forwardOpenEBall lawvereEDist x (ENNReal.ofReal r) = Set.Iio (x + r) := by
  rw [show lawvereEDist = fun u v ↦ ENNReal.ofReal (max (v - u) 0) from rfl,
    forwardOpenEBall_ofReal (fun _ _ ↦ le_max_right _ _)]
  ext y
  simp only [QuasiUniformity.mem_forwardOpenBall, max_lt_iff, mem_Iio]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hr⟩⟩

/-- Backward open ball of `lawvereEDist` at $x$ of positive real radius $r$ is $(x - r, \infty)$,
demonstrating geometric asymmetry between forward and backward balls. -/
theorem backwardOpenEBall_lawvereEDist (x : ℝ) {r : ℝ} (hr : 0 < r) :
    backwardOpenEBall lawvereEDist x (ENNReal.ofReal r) = Set.Ioi (x - r) := by
  rw [show lawvereEDist = fun u v ↦ ENNReal.ofReal (max (v - u) 0) from rfl,
    backwardOpenEBall_ofReal (fun _ _ ↦ le_max_right _ _)]
  ext y
  simp only [mem_backwardOpenBall, max_lt_iff, mem_Ioi]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hr⟩⟩

/-- Discrete $\top$-off-diagonal extended metric on `Bool`, taking value $0$ on the diagonal and
$\top$ off the diagonal. -/
def discreteTopBoolEDist (x y : Bool) : ℝ≥0∞ :=
  if x = y then 0 else ⊤

lemma discreteTopBoolEDist_def (x y : Bool) :
    discreteTopBoolEDist x y = if x = y then 0 else ⊤ := rfl

@[simp, grind =]
lemma discreteTopBoolEDist_apply (x y : Bool) :
    discreteTopBoolEDist x y = if x = y then 0 else ⊤ := rfl

/-- Positive witness: `discreteTopBoolEDist` is a symmetric, strongly separating extended weak
metric on `Bool` that fails `IsWeakEMetric.IsFinite`. -/
theorem isWeakEMetric_discreteTopBoolEDist :
    IsWeakEMetric discreteTopBoolEDist ∧
      IsWeakEMetric.IsSymmetric discreteTopBoolEDist ∧
      IsWeakEMetric.IsStronglySeparating discreteTopBoolEDist ∧
      ¬ IsWeakEMetric.IsFinite discreteTopBoolEDist := by
  have hweak : IsWeakEMetric discreteTopBoolEDist := by
    refine ⟨fun x ↦ by simp, fun x y z ↦ ?_⟩
    by_cases hxz : x = z
    · simp [hxz]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp [hxy]
  refine ⟨hweak, fun x y ↦ by simp [eq_comm], ?_, ?_⟩
  · rw [hweak.isStronglySeparating_iff_eq_of_eq_zero]
    intro x y hxy
    by_contra hne
    simp [hne] at hxy
  · intro hfin
    have hft := hfin false true
    simp at hft

/-- Zero extended metric on `Bool`, assigning $0$ to every pair of points. -/
def zeroBoolEDist : Bool → Bool → ℝ≥0∞ := fun _ _ ↦ 0

lemma zeroBoolEDist_def (x y : Bool) : zeroBoolEDist x y = 0 := rfl

@[simp, grind =]
lemma zeroBoolEDist_apply (x y : Bool) : zeroBoolEDist x y = 0 := rfl

/-- Witness: `zeroBoolEDist` is a symmetric, finite extended weak metric on `Bool` that fails
`IsWeakEMetric.IsWeaklySeparating` (and hence also `IsWeakEMetric.IsStronglySeparating`). -/
theorem isWeakEMetric_zeroBoolEDist :
    IsWeakEMetric zeroBoolEDist ∧
      IsWeakEMetric.IsSymmetric zeroBoolEDist ∧
      IsWeakEMetric.IsFinite zeroBoolEDist ∧
      ¬ IsWeakEMetric.IsWeaklySeparating zeroBoolEDist := by
  refine ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ ↦ rfl, fun _ _ ↦ ENNReal.zero_lt_top, ?_⟩
  intro hsep
  have hft : false = true := hsep.eq_of_eq_zero_of_eq_zero rfl rfl
  exact Bool.false_ne_true hft

end Witnesses

end Metric

end
