module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

import TauCeti.Analysis.Convex.KreinMilman

/-!
# Gelfand Integration, Weak-$*$ Measurability, and Weak-$*$ Compact Convex Hulls

Milman's converse to Krein–Milman, weak-$*$ Borel and cylindrical measurability on duals of
separable spaces, weak-$*$ scalar integrability, Gelfand integration via the sequential closed
graph theorem, and the weak-$*$ closed convex mean-value theorem.

## Main declarations

- `extremePoints_closure_convexHull_subset`: Milman's converse to Krein–Milman.
- `WeakDual.eval`, `WeakDual.evalStrongDualEquiv`, `WeakDual.isCompact_closure_convexHull`,
  `WeakDual.extremePoints_closure_convexHull_subset`: weak-$*$ evaluation duality and compact hulls.
- `WeakDual.cylindricalMeasurableSpace`, `MeasureTheory.IsWeakStarScalarlyMeasurable`,
  `WeakDual.closedBallDenseEval`, `WeakDual.polishSpace_closedBall`,
  `WeakDual.borel_eq_cylindricalMeasurableSpace`: cylindrical and weak-$*$ Borel measurability.
- `MeasureTheory.IsWeakStarScalarlyIntegrable`, `MeasureTheory.gelfandOperator`,
  `MeasureTheory.gelfandIntegral`, `MeasureTheory.setGelfandIntegral`,
  `WeakDual.smul_setGelfandIntegral_mem_of_isClosed_of_convex`: Gelfand integration via the
  sequential closed graph theorem and the weak-$*$ closed convex mean-value theorem.
-/

@[expose] public section

section MilmanConverse

open Set

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Milman's Theorem** (converse to Krein–Milman): in a Hausdorff locally convex real topological
vector space, if $A$ and $\overline{\mathrm{co}}(A)$ are compact, then
$\mathrm{ex}\,\overline{\mathrm{co}}(A) \subseteq A$. -/
theorem extremePoints_closure_convexHull_subset [LocallyConvexSpace ℝ F] [T2Space F] {A : Set F}
    (hA : IsCompact A) (hK : IsCompact (closure (convexHull ℝ A))) :
    (closure (convexHull ℝ A)).extremePoints ℝ ⊆ A :=
  (TauCeti.extremePoints_closure_convexHull_subset_closure hK).trans hA.isClosed.closure_eq.subset

end MilmanConverse

namespace WeakDual

section EvalAndDuality

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Evaluation at $x \in E$ as a continuous linear functional on `WeakDual ℝ E`. -/
noncomputable def eval (x : E) : WeakDual ℝ E →L[ℝ] ℝ :=
  LinearMap.IsWeak.eval (WeakDual.pairing ℝ E) x

/-- Definitional equation for `WeakDual.eval`. -/
lemma eval_def (x : E) : eval x = LinearMap.IsWeak.eval (WeakDual.pairing ℝ E) x := rfl

/-- Pointwise extensionality for elements of `WeakDual ℝ E`. -/
@[ext (iff := false)]
lemma ext {xStar yStar : WeakDual ℝ E} (h : ∀ x : E, xStar x = yStar x) : xStar = yStar :=
  DFunLike.ext xStar yStar h

/-- Pointwise extensionality equivalence for elements of `WeakDual ℝ E`. -/
lemma ext_iff {xStar yStar : WeakDual ℝ E} : xStar = yStar ↔ ∀ x : E, xStar x = yStar x :=
  DFunLike.ext_iff

/-- Applying `WeakDual.eval x` to `xStar` evaluates `xStar` at `x`. -/
@[simp, grind =] lemma eval_apply (x : E) (xStar : WeakDual ℝ E) : eval x xStar = xStar x := rfl

/-- Pointwise evaluation of `0 : WeakDual ℝ E`. -/
lemma zero_apply' (x : E) : (0 : WeakDual ℝ E) x = 0 := map_zero (eval x)

/-- Pointwise evaluation of a sum in `WeakDual ℝ E`. -/
lemma add_apply' (xStar yStar : WeakDual ℝ E) (x : E) :
    (xStar + yStar) x = xStar x + yStar x := map_add (eval x) xStar yStar

/-- Pointwise evaluation of a negation in `WeakDual ℝ E`. -/
lemma neg_apply' (xStar : WeakDual ℝ E) (x : E) : (-xStar) x = -xStar x := map_neg (eval x) xStar

/-- Pointwise evaluation of a difference in `WeakDual ℝ E`. -/
lemma sub_apply' (xStar yStar : WeakDual ℝ E) (x : E) :
    (xStar - yStar) x = xStar x - yStar x := map_sub (eval x) xStar yStar

/-- Pointwise evaluation of a real scalar multiple in `WeakDual ℝ E`. -/
lemma smul_apply' (c : ℝ) (xStar : WeakDual ℝ E) (x : E) :
    (c • xStar) x = c * xStar x := map_smul (eval x) c xStar

/-- Every weak-$*$ continuous linear functional on `WeakDual ℝ E` equals `WeakDual.eval x`. -/
theorem exists_eq_eval (Λ : WeakDual ℝ E →L[ℝ] ℝ) : ∃ x : E, Λ = eval x :=
  let ⟨x, hx⟩ := exists_forall_apply_eq_apply Λ; ⟨x, ContinuousLinearMap.ext hx⟩

variable [SeparatingDual ℝ E]

/-- Canonical linear equivalence identifying $E$ with the topological dual of `WeakDual ℝ E`. -/
noncomputable def evalStrongDualEquiv : E ≃ₗ[ℝ] (WeakDual ℝ E →L[ℝ] ℝ) :=
  LinearMap.IsCompatibleDual.equiv (WeakDual.pairing ℝ E) fun _ _ h ↦
    SeparatingDual.eq_iff_forall_dual_eq.mpr fun f ↦
      DFunLike.congr_fun h (StrongDual.toWeakDual f)

/-- Definitional equation for `WeakDual.evalStrongDualEquiv`. -/
lemma evalStrongDualEquiv_def :
    evalStrongDualEquiv (E := E) =
      LinearMap.IsCompatibleDual.equiv (WeakDual.pairing ℝ E) fun _ _ h ↦
        SeparatingDual.eq_iff_forall_dual_eq.mpr fun f ↦
          DFunLike.congr_fun h (StrongDual.toWeakDual f) := rfl

/-- Applying `WeakDual.evalStrongDualEquiv x` to `xStar` evaluates `xStar` at `x`. -/
@[simp, grind =] lemma evalStrongDualEquiv_apply (x : E) (xStar : WeakDual ℝ E) :
    evalStrongDualEquiv x xStar = xStar x :=
  LinearMap.IsCompatibleDual.equiv_apply_apply _ x xStar

/-- Evaluating `xStar` at `WeakDual.evalStrongDualEquiv.symm Λ` recovers `Λ xStar`. -/
@[simp, grind =] lemma apply_evalStrongDualEquiv_symm (Λ : WeakDual ℝ E →L[ℝ] ℝ)
    (xStar : WeakDual ℝ E) : xStar (evalStrongDualEquiv.symm Λ) = Λ xStar := by
  rw [← evalStrongDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `WeakDual.evalStrongDualEquiv.symm` sends `WeakDual.eval x` back to `x`. -/
@[simp, grind =] lemma evalStrongDualEquiv_symm_eval (x : E) :
    evalStrongDualEquiv.symm (eval x) = x :=
  evalStrongDualEquiv.symm_apply_eq.mpr <|
    ContinuousLinearMap.ext fun xStar ↦ (evalStrongDualEquiv_apply x xStar).symm

end EvalAndDuality

section ConvexHull

open Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : Set (WeakDual ℝ E)} {r : ℝ}

/-- If $A \subseteq B_{E^*}(0, r)$, then $\overline{\mathrm{co}}(A) \subseteq B_{E^*}(0, r)$. -/
theorem closure_convexHull_subset_closedBall (hA : A ⊆ toStrongDual ⁻¹' Metric.closedBall 0 r) :
    closure (convexHull ℝ A) ⊆ toStrongDual ⁻¹' Metric.closedBall 0 r :=
  closure_minimal (convexHull_min hA ((convex_closedBall (0 : StrongDual ℝ E) r).linear_preimage
    toStrongDual.toLinearMap)) (isClosed_closedBall 0 r)

/-- By Banach–Alaoglu, $A \subseteq B_{E^*}(0, r)$ implies $\overline{\mathrm{co}}(A)$ is weak-$*$
compact. -/
theorem isCompact_closure_convexHull_of_subset_closedBall
    (hA : A ⊆ toStrongDual ⁻¹' Metric.closedBall 0 r) : IsCompact (closure (convexHull ℝ A)) :=
  (isCompact_closedBall (0 : StrongDual ℝ E) r).of_isClosed_subset isClosed_closure
    (closure_convexHull_subset_closedBall hA)

/-- By Banach–Alaoglu and Krein–Milman, $A \subseteq B_{E^*}(0, r)$ implies
$\overline{\mathrm{co}}(\mathrm{ex}\,\overline{\mathrm{co}}(A)) = \overline{\mathrm{co}}(A)$. -/
theorem closure_convexHull_extremePoints_of_subset_closedBall
    (hA : A ⊆ toStrongDual ⁻¹' Metric.closedBall 0 r) :
    closure (convexHull ℝ ((closure (convexHull ℝ A)).extremePoints ℝ)) =
      closure (convexHull ℝ A) :=
  closure_convexHull_extremePoints (isCompact_closure_convexHull_of_subset_closedBall hA)
    (convex_convexHull ℝ A).closure

/-- Specialization of Milman's theorem to `WeakDual ℝ E` for weak-$*$ compact $A \subseteq B_r$. -/
theorem extremePoints_closure_convexHull_subset_of_subset_closedBall (hA_comp : IsCompact A)
    (hA_ball : A ⊆ toStrongDual ⁻¹' Metric.closedBall 0 r) :
    (closure (convexHull ℝ A)).extremePoints ℝ ⊆ A :=
  _root_.extremePoints_closure_convexHull_subset hA_comp
    (isCompact_closure_convexHull_of_subset_closedBall hA_ball)

variable [CompleteSpace E]

/-- On the weak-$*$ dual of a Banach space $E$, $\overline{\mathrm{co}}(A)$ is weak-$*$ compact
whenever $A$ is weak-$*$ compact. -/
theorem isCompact_closure_convexHull (hA_comp : IsCompact A) :
    IsCompact (closure (convexHull ℝ A)) := by
  have hb := (isBounded_iff_isVonNBounded (𝕜 := ℝ) (E := E)).mpr (hA_comp.isVonNBounded ℝ)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp hb
  exact isCompact_closure_convexHull_of_subset_closedBall hr

/-- On the weak-$*$ dual of a Banach space $E$, $\overline{\mathrm{co}}(A)$ equals the weak-$*$
closed convex hull of its extreme points whenever $A$ is weak-$*$ compact. -/
theorem closure_convexHull_extremePoints (hA_comp : IsCompact A) :
    closure (convexHull ℝ ((closure (convexHull ℝ A)).extremePoints ℝ)) =
      closure (convexHull ℝ A) :=
  _root_.closure_convexHull_extremePoints (isCompact_closure_convexHull hA_comp)
    (convex_convexHull ℝ A).closure

/-- On the weak-$*$ dual of a Banach space $E$, every extreme point of $\overline{\mathrm{co}}(A)$
belongs to $A$ whenever $A$ is weak-$*$ compact. -/
theorem extremePoints_closure_convexHull_subset (hA_comp : IsCompact A) :
    (closure (convexHull ℝ A)).extremePoints ℝ ⊆ A :=
  _root_.extremePoints_closure_convexHull_subset hA_comp (isCompact_closure_convexHull hA_comp)

end ConvexHull

end WeakDual

section WeakStarMeasurability

open Set

variable {α E : Type*} [MeasurableSpace α] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

variable (E) in
/-- Cylindrical $\sigma$-algebra on `WeakDual ℝ E`, generated by `WeakDual.eval x` ($x \in E$). -/
@[instance_reducible] noncomputable def WeakDual.cylindricalMeasurableSpace :
    MeasurableSpace (WeakDual ℝ E) := ⨆ x : E, MeasurableSpace.comap (WeakDual.eval x) inferInstance

variable (E) in
/-- Definitional equation for `WeakDual.cylindricalMeasurableSpace`. -/
lemma WeakDual.cylindricalMeasurableSpace_def :
    WeakDual.cylindricalMeasurableSpace E =
      ⨆ x : E, MeasurableSpace.comap (WeakDual.eval x) inferInstance := rfl

/-- The cylindrical $\sigma$-algebra on `WeakDual ℝ E` is at most `borel (WeakDual ℝ E)`. -/
theorem WeakDual.cylindricalMeasurableSpace_le_borel :
    WeakDual.cylindricalMeasurableSpace E ≤ borel (WeakDual ℝ E) :=
  iSup_le fun x ↦ BorelSpace.measurable_eq (α := ℝ) ▸
    (WeakDual.eval x).continuous.borel_measurable.comap_le

namespace MeasureTheory

/-- A map $f : \alpha \to E^*$ into `WeakDual ℝ E` is weak-$*$ scalarly measurable if for every
$x \in E$, $t \mapsto f(t)(x)$ is measurable. -/
def IsWeakStarScalarlyMeasurable (f : α → WeakDual ℝ E) : Prop :=
  ∀ x : E, Measurable (fun t ↦ f t x)

variable {f g : α → WeakDual ℝ E}

/-- Definitional characterization of `MeasureTheory.IsWeakStarScalarlyMeasurable`. -/
@[simp, grind =] lemma isWeakStarScalarlyMeasurable_iff :
    IsWeakStarScalarlyMeasurable f ↔ ∀ x : E, Measurable (fun t ↦ f t x) := Iff.rfl

/-- Weak-$*$ scalar measurability is equivalent to measurability into
`WeakDual.cylindricalMeasurableSpace E`. -/
theorem isWeakStarScalarlyMeasurable_iff_measurable_cylindrical :
    IsWeakStarScalarlyMeasurable f ↔
      @Measurable α (WeakDual ℝ E) _ (WeakDual.cylindricalMeasurableSpace E) f := by
  let _ : MeasurableSpace (WeakDual ℝ E) := WeakDual.cylindricalMeasurableSpace E
  rw [isWeakStarScalarlyMeasurable_iff, measurable_iff_comap_le,
    WeakDual.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  simp only [iSup_le_iff, MeasurableSpace.comap_comp]
  simp_rw [Function.comp_def, WeakDual.eval_apply]
  exact forall_congr' fun _ ↦ measurable_iff_comap_le

/-- Every constant map into `WeakDual ℝ E` is weak-$*$ scalarly measurable. -/
lemma isWeakStarScalarlyMeasurable_const (xStar : WeakDual ℝ E) :
    IsWeakStarScalarlyMeasurable (fun _ : α ↦ xStar) := fun _ ↦ measurable_const

/-- The zero map into `WeakDual ℝ E` is weak-$*$ scalarly measurable. -/
lemma isWeakStarScalarlyMeasurable_zero : IsWeakStarScalarlyMeasurable (0 : α → WeakDual ℝ E) :=
  fun x ↦ (funext fun _ ↦ WeakDual.zero_apply' x) ▸ measurable_const

/-- Sum of two weak-$*$ scalarly measurable maps is weak-$*$ scalarly measurable. -/
lemma IsWeakStarScalarlyMeasurable.add (hf : IsWeakStarScalarlyMeasurable f)
    (hg : IsWeakStarScalarlyMeasurable g) : IsWeakStarScalarlyMeasurable (f + g) :=
  fun x ↦ (funext fun t ↦ WeakDual.add_apply' (f t) (g t) x).symm ▸ (hf x).add (hg x)

/-- Negation of a weak-$*$ scalarly measurable map is weak-$*$ scalarly measurable. -/
lemma IsWeakStarScalarlyMeasurable.neg (hf : IsWeakStarScalarlyMeasurable f) :
    IsWeakStarScalarlyMeasurable (-f) :=
  fun x ↦ (funext fun t ↦ WeakDual.neg_apply' (f t) x).symm ▸ (hf x).neg

/-- Difference of two weak-$*$ scalarly measurable maps is weak-$*$ scalarly measurable. -/
lemma IsWeakStarScalarlyMeasurable.sub (hf : IsWeakStarScalarlyMeasurable f)
    (hg : IsWeakStarScalarlyMeasurable g) : IsWeakStarScalarlyMeasurable (f - g) :=
  fun x ↦ (funext fun t ↦ WeakDual.sub_apply' (f t) (g t) x).symm ▸ (hf x).sub (hg x)

/-- Constant real scalar multiple of a weak-$*$ scalarly measurable map is weak-$*$ scalarly
measurable. -/
lemma IsWeakStarScalarlyMeasurable.const_smul (hf : IsWeakStarScalarlyMeasurable f) (c : ℝ) :
    IsWeakStarScalarlyMeasurable (fun t ↦ c • f t) :=
  fun x ↦ (funext fun t ↦ WeakDual.smul_apply' c (f t) x).symm ▸ (hf x).const_mul c

/-- Pointwise real-measurable scalar multiple of a weak-$*$ scalarly measurable map is weak-$*$
scalarly measurable. -/
lemma IsWeakStarScalarlyMeasurable.smul {φ : α → ℝ} (hφ : Measurable φ)
    (hf : IsWeakStarScalarlyMeasurable f) : IsWeakStarScalarlyMeasurable (fun t ↦ φ t • f t) :=
  fun x ↦ (funext fun t ↦ WeakDual.smul_apply' (φ t) (f t) x).symm ▸ hφ.mul (hf x)

/-- Indicator of a weak-$*$ scalarly measurable map on a measurable set is weak-$*$ scalarly
measurable. -/
lemma IsWeakStarScalarlyMeasurable.indicator (hf : IsWeakStarScalarlyMeasurable f) {s : Set α}
    (hs : MeasurableSet s) : IsWeakStarScalarlyMeasurable (s.indicator f) := fun x ↦
  (show (fun t ↦ s.indicator f t x) = s.indicator (fun t ↦ f t x) from
    funext fun t ↦ by by_cases ht : t ∈ s <;> simp [ht]) ▸ (hf x).indicator hs

end MeasureTheory

end WeakStarMeasurability

section WeakStarBorelSeparable

open Set TopologicalSpace

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `WeakDual ℝ E` is exhausted by the countable union of its integer-radius dual closed balls. -/
theorem WeakDual.iUnion_closedBall_nat_eq_univ :
    (⋃ m : ℕ, WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (m : ℝ)) =
      (univ : Set (WeakDual ℝ E)) := by
  ext xStar; simpa [Metric.mem_closedBall, dist_zero_right] using
    exists_nat_ge ‖WeakDual.toStrongDual xStar‖

section SeparablePredual

variable [SeparableSpace E]

variable (E) in
/-- Evaluation on the dual closed ball of radius $r$ in `WeakDual ℝ E` along `denseSeq E`. -/
noncomputable def WeakDual.closedBallDenseEval (r : ℝ)
    (xStar : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) : ℕ → ℝ :=
  fun n ↦ xStar.val (denseSeq E n)

variable (E) in
/-- Definitional equation for `WeakDual.closedBallDenseEval`. -/
lemma WeakDual.closedBallDenseEval_def (r : ℝ)
    (xStar : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) :
    WeakDual.closedBallDenseEval E r xStar = fun n ↦ xStar.val (denseSeq E n) := rfl

/-- Applying `WeakDual.closedBallDenseEval E r xStar` at index `n` evaluates `xStar` at
`denseSeq E n`. -/
@[simp, grind =] lemma WeakDual.closedBallDenseEval_apply (r : ℝ)
    (xStar : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) (n : ℕ) :
    WeakDual.closedBallDenseEval E r xStar n = xStar.val (denseSeq E n) := rfl

/-- On each dual norm closed ball $B_r \subseteq E^*$, evaluation along `denseSeq E` is a closed
topological embedding into $\mathbb{R}^{\mathbb{N}}$. -/
theorem WeakDual.isClosedEmbedding_closedBallDenseEval (r : ℝ) :
    Topology.IsClosedEmbedding (WeakDual.closedBallDenseEval E r) := by
  have : CompactSpace (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 r)
  have hcont : Continuous (WeakDual.closedBallDenseEval E r) :=
    continuous_pi fun n ↦ WeakDual.continuous_eval continuous_subtypeVal (denseSeq E n)
  exact hcont.isClosedEmbedding fun xStar yStar hxy ↦ Subtype.ext <| DFunLike.ext' <|
    (map_continuous xStar.val).ext_on (denseRange_denseSeq E) (map_continuous yStar.val)
      (Set.eqOn_range.mpr hxy)

/-- Each dual norm closed ball in `WeakDual ℝ E` is a Polish space when $E$ is separable. -/
theorem WeakDual.polishSpace_closedBall (r : ℝ) :
    PolishSpace (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) :=
  (WeakDual.isClosedEmbedding_closedBallDenseEval (E := E) r).polishSpace

namespace WeakDual

/-- When $E$ is a separable seminormed space, `WeakDual ℝ E` is weak-$*$ separable. -/
instance instSeparableSpace : SeparableSpace (WeakDual ℝ E) := by
  rw [← isSeparable_univ_iff, ← WeakDual.iUnion_closedBall_nat_eq_univ (E := E)]
  exact isSeparable_iUnion.mpr fun m ↦
    let _ := WeakDual.polishSpace_closedBall (E := E) (m : ℝ); IsSeparable.of_subtype _

end WeakDual

/-- For $r \ge 0$ and separable $E$, $\|x^*\|_{E^*} \le r$ iff $|x^*(x_n)| \le r \|x_n\|$ on
`denseSeq E`. -/
theorem WeakDual.norm_toStrongDual_le_iff_forall_denseSeq {xStar : WeakDual ℝ E} {r : ℝ}
    (hr : 0 ≤ r) :
    ‖WeakDual.toStrongDual xStar‖ ≤ r ↔
      ∀ n : ℕ, |xStar (denseSeq E n)| ≤ r * ‖denseSeq E n‖ := by
  refine ⟨fun h n ↦ (Real.norm_eq_abs _).symm.trans_le <|
    ((WeakDual.toStrongDual xStar).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h ↦ ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_⟩
  have hclosed : IsClosed {y : E | |xStar y| ≤ r * ‖y‖} :=
    isClosed_le (continuous_abs.comp (WeakDual.toStrongDual xStar).continuous)
      (continuous_const.mul continuous_norm)
  exact (Real.norm_eq_abs _).trans_le
    (closure_minimal (Set.range_subset_iff.mpr h) hclosed (denseRange_denseSeq E x))

/-- Every dual norm closed ball belongs to `WeakDual.cylindricalMeasurableSpace E` for separable
$E$. -/
theorem WeakDual.measurableSet_cylindrical_closedBall (r : ℝ) :
    @MeasurableSet (WeakDual ℝ E) (WeakDual.cylindricalMeasurableSpace E)
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r) := by
  let _ : MeasurableSpace (WeakDual ℝ E) := WeakDual.cylindricalMeasurableSpace E
  by_cases hr : 0 ≤ r
  · have heq : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r =
        ⋂ n : ℕ, {xStar : WeakDual ℝ E | |xStar (denseSeq E n)| ≤ r * ‖denseSeq E n‖} := by
      ext xStar
      simpa [Metric.mem_closedBall, dist_zero_right] using
        WeakDual.norm_toStrongDual_le_iff_forall_denseSeq hr
    rw [heq]; refine MeasurableSet.iInter fun n ↦ ?_
    have heval : Measurable (WeakDual.eval (denseSeq E n)) :=
      Measurable.of_comap_le (le_iSup (fun x : E ↦
        MeasurableSpace.comap (WeakDual.eval x) inferInstance) (denseSeq E n))
    exact (continuous_abs.measurable.comp heval) isClosed_Iic.measurableSet
  · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr), preimage_empty]; exact MeasurableSet.empty

/-- The dual norm on `WeakDual ℝ E` is cylindrically measurable when $E$ is separable. -/
theorem WeakDual.measurable_cylindrical_norm_toStrongDual :
    @Measurable (WeakDual ℝ E) ℝ (WeakDual.cylindricalMeasurableSpace E) _
      (fun xStar ↦ ‖WeakDual.toStrongDual xStar‖) := by
  let _ : MeasurableSpace (WeakDual ℝ E) := WeakDual.cylindricalMeasurableSpace E
  refine measurable_of_Iic fun r ↦ ?_
  have heq : (fun xStar : WeakDual ℝ E ↦ ‖WeakDual.toStrongDual xStar‖) ⁻¹' Iic r =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r := by
    ext xStar; simp [Metric.mem_closedBall, dist_zero_right]
  exact heq ▸ WeakDual.measurableSet_cylindrical_closedBall r

/-- When $E$ is separable, `borel (WeakDual ℝ E)` equals `WeakDual.cylindricalMeasurableSpace E`. -/
theorem WeakDual.borel_eq_cylindricalMeasurableSpace :
    borel (WeakDual ℝ E) = WeakDual.cylindricalMeasurableSpace E := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦ ?_)
    WeakDual.cylindricalMeasurableSpace_le_borel
  let mCyl : MeasurableSpace (WeakDual ℝ E) := WeakDual.cylindricalMeasurableSpace E
  let B (m : ℕ) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (m : ℝ)
  have hU_union : U = ⋃ m : ℕ, U ∩ B m := by
    rw [← inter_iUnion, WeakDual.iUnion_closedBall_nat_eq_univ, inter_univ]
  rw [hU_union]; refine @MeasurableSet.iUnion _ _ mCyl _ _ fun m ↦ ?_
  have hemb := (WeakDual.isClosedEmbedding_closedBallDenseEval (E := E) (m : ℝ)).isEmbedding
  have hsub_borel : borel (B m) ≤ MeasurableSpace.comap (Subtype.val : B m → _) mCyl := by
    rw [hemb.eq_induced, borel_comap, ← BorelSpace.measurable_eq (α := ℕ → ℝ)]
    let _ : MeasurableSpace (B m) := MeasurableSpace.comap Subtype.val mCyl
    refine (Measurable.of_eval fun n ↦ ?_).comap_le
    have heval : @Measurable (WeakDual ℝ E) ℝ mCyl _ (WeakDual.eval (denseSeq E n)) :=
      Measurable.of_comap_le (le_iSup (fun x : E ↦
        MeasurableSpace.comap (WeakDual.eval x) inferInstance) (denseSeq E n))
    exact heval.comp (Measurable.of_comap_le le_rfl)
  obtain ⟨T, hT_meas, hT_eq⟩ := hsub_borel _
    (MeasurableSpace.GenerateMeasurable.basic _ (hU.preimage continuous_subtypeVal))
  have h_inter : U ∩ B m = T ∩ B m := Set.ext fun xStar ↦
    ⟨fun ⟨hxU, hxB⟩ ↦ ⟨show (⟨xStar, hxB⟩ : B m) ∈ Subtype.val ⁻¹' T by rwa [hT_eq], hxB⟩,
      fun ⟨hxT, hxB⟩ ↦ ⟨show (⟨xStar, hxB⟩ : B m) ∈ Subtype.val ⁻¹' U by rwa [← hT_eq], hxB⟩⟩
  exact h_inter ▸ @MeasurableSet.inter _ mCyl _ _ hT_meas
    (WeakDual.measurableSet_cylindrical_closedBall (m : ℝ))

/-- For separable $E$, weak-$*$ Borel measurability is equivalent to weak-$*$ scalar
measurability. -/
theorem MeasureTheory.measurable_borel_iff_isWeakStarScalarlyMeasurable {f : α → WeakDual ℝ E} :
    @Measurable α (WeakDual ℝ E) _ (borel (WeakDual ℝ E)) f ↔
      MeasureTheory.IsWeakStarScalarlyMeasurable f := by
  rw [WeakDual.borel_eq_cylindricalMeasurableSpace,
    MeasureTheory.isWeakStarScalarlyMeasurable_iff_measurable_cylindrical]

/-- When $E$ is separable and `WeakDual ℝ E` carries its Borel $\sigma$-algebra, measurability of
$f : \alpha \to E^*$ is equivalent to weak-$*$ scalar measurability. -/
theorem MeasureTheory.measurable_iff_isWeakStarScalarlyMeasurable
    [MeasurableSpace (WeakDual ℝ E)] [BorelSpace (WeakDual ℝ E)] {f : α → WeakDual ℝ E} :
    Measurable f ↔ MeasureTheory.IsWeakStarScalarlyMeasurable f := by
  rw [BorelSpace.measurable_eq (α := WeakDual ℝ E)]
  exact MeasureTheory.measurable_borel_iff_isWeakStarScalarlyMeasurable

/-- When $E$ is separable, every weak-$*$ scalarly measurable map $f : \alpha \to E^*$ has
measurable dual norm $t \mapsto \|f(t)\|_{E^*}$. -/
theorem MeasureTheory.IsWeakStarScalarlyMeasurable.measurable_norm_toStrongDual
    {f : α → WeakDual ℝ E} (hf : MeasureTheory.IsWeakStarScalarlyMeasurable f) :
    Measurable (fun t ↦ ‖WeakDual.toStrongDual (f t)‖) := by
  let _ : MeasurableSpace (WeakDual ℝ E) := WeakDual.cylindricalMeasurableSpace E
  exact WeakDual.measurable_cylindrical_norm_toStrongDual.comp
    (MeasureTheory.isWeakStarScalarlyMeasurable_iff_measurable_cylindrical.mp hf)

end SeparablePredual

/-- When `StrongDual ℝ E` is separable, the pullback of `borel (StrongDual ℝ E)` along
`WeakDual.toStrongDual` equals `borel (WeakDual ℝ E)`. -/
theorem WeakDual.comap_toStrongDual_borel_eq_borel [SeparableSpace (StrongDual ℝ E)] :
    MeasurableSpace.comap (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) (borel (StrongDual ℝ E)) =
      borel (WeakDual ℝ E) := by
  refine le_antisymm (Measurable.comap_le (Measurable.of_le_map
    (MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦ ?_))) fun s hs ↦
    ⟨StrongDual.toWeakDual ⁻¹' s,
      (NormedSpace.Dual.toWeakDual_continuous (𝕜 := ℝ) (E := E)).borel_measurable hs, by ext; simp⟩
  let S := {p : ℕ × ℕ |
    Metric.closedBall (denseSeq (StrongDual ℝ E) p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hU_eq : U = ⋃ p : S,
      Metric.closedBall (denseSeq (StrongDual ℝ E) p.val.1) (1 / ((p.val.2 : ℝ) + 1)) := by
    ext y; simp only [mem_iUnion, Subtype.exists]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hp, hy⟩ ↦ hp hy⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq (StrongDual ℝ E)).exists_dist_lt y
      (by positivity : 0 < 1 / ((k : ℝ) + 1))
    exact ⟨(n, k), fun z hz ↦ hball ((dist_triangle_right _ _ _).trans_lt
      ((add_le_add hz hn.le).trans_lt ((add_lt_add hk hk).trans_eq (add_halves ε)))),
      Metric.mem_closedBall.mpr hn.le⟩
  rw [hU_eq]; refine @MeasurableSet.iUnion _ _
    (MeasurableSpace.map WeakDual.toStrongDual (borel (WeakDual ℝ E))) _ _ fun p ↦ ?_
  change @MeasurableSet (WeakDual ℝ E) (borel (WeakDual ℝ E)) (WeakDual.toStrongDual ⁻¹' _)
  rw [borel_eq_generateFrom_isClosed]
  exact MeasurableSpace.measurableSet_generateFrom (WeakDual.isClosed_closedBall _ _)

/-- When `StrongDual ℝ E` is separable, norm Borel measurability of $f : \alpha \to E^*$ is
equivalent to weak-$*$ Borel measurability. -/
theorem MeasureTheory.measurable_toStrongDual_iff_measurable_borel
    [SeparableSpace (StrongDual ℝ E)] {f : α → WeakDual ℝ E} :
    @Measurable α (StrongDual ℝ E) _ (borel (StrongDual ℝ E))
        (fun t ↦ WeakDual.toStrongDual (f t)) ↔
      @Measurable α (WeakDual ℝ E) _ (borel (WeakDual ℝ E)) f := by
  let _ : MeasurableSpace (StrongDual ℝ E) := borel (StrongDual ℝ E)
  let _ : MeasurableSpace (WeakDual ℝ E) := borel (WeakDual ℝ E)
  rw [← Function.comp_def, measurable_iff_comap_le, ← MeasurableSpace.comap_comp,
    WeakDual.comap_toStrongDual_borel_eq_borel, ← measurable_iff_comap_le]

/-- When `StrongDual ℝ E` and $E$ are separable, norm Borel measurability of $f : \alpha \to E^*$
is equivalent to weak-$*$ scalar measurability. -/
theorem MeasureTheory.measurable_toStrongDual_iff_isWeakStarScalarlyMeasurable
    [SeparableSpace E] [SeparableSpace (StrongDual ℝ E)] {f : α → WeakDual ℝ E} :
    @Measurable α (StrongDual ℝ E) _ (borel (StrongDual ℝ E))
        (fun t ↦ WeakDual.toStrongDual (f t)) ↔
      MeasureTheory.IsWeakStarScalarlyMeasurable f :=
  MeasureTheory.measurable_toStrongDual_iff_measurable_borel.trans
    MeasureTheory.measurable_borel_iff_isWeakStarScalarlyMeasurable

end WeakStarBorelSeparable

section GelfandIntegration

open Set Filter Function MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

section TopologicalVectorSpace

variable {α E : Type*} [MeasurableSpace α] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A map $f : \alpha \to E^*$ into `WeakDual ℝ E` is weak-$*$ scalarly integrable with respect to
$\mu$ if for every $x \in E$, $t \mapsto f(t)(x)$ is Bochner integrable. -/
def IsWeakStarScalarlyIntegrable (f : α → WeakDual ℝ E) (μ : Measure α) : Prop :=
  ∀ x : E, Integrable (fun t ↦ f t x) μ

variable {μ : Measure α} {f g : α → WeakDual ℝ E}

/-- Definitional characterization of `MeasureTheory.IsWeakStarScalarlyIntegrable`. -/
@[simp, grind =] lemma isWeakStarScalarlyIntegrable_iff :
    IsWeakStarScalarlyIntegrable f μ ↔ ∀ x : E, Integrable (fun t ↦ f t x) μ := Iff.rfl

/-- The zero map into `WeakDual ℝ E` is weak-$*$ scalarly integrable. -/
lemma isWeakStarScalarlyIntegrable_zero (μ : Measure α) :
    IsWeakStarScalarlyIntegrable (0 : α → WeakDual ℝ E) μ :=
  fun x ↦ (funext fun _ ↦ WeakDual.zero_apply' x).symm ▸ integrable_zero α ℝ μ

/-- Sum of two weak-$*$ scalarly integrable maps is weak-$*$ scalarly integrable. -/
lemma IsWeakStarScalarlyIntegrable.add (hf : IsWeakStarScalarlyIntegrable f μ)
    (hg : IsWeakStarScalarlyIntegrable g μ) : IsWeakStarScalarlyIntegrable (f + g) μ :=
  fun x ↦ (funext fun t ↦ WeakDual.add_apply' (f t) (g t) x).symm ▸ (hf x).add (hg x)

/-- Negation of a weak-$*$ scalarly integrable map is weak-$*$ scalarly integrable. -/
lemma IsWeakStarScalarlyIntegrable.neg (hf : IsWeakStarScalarlyIntegrable f μ) :
    IsWeakStarScalarlyIntegrable (-f) μ :=
  fun x ↦ (funext fun t ↦ WeakDual.neg_apply' (f t) x).symm ▸ (hf x).neg

/-- Difference of two weak-$*$ scalarly integrable maps is weak-$*$ scalarly integrable. -/
lemma IsWeakStarScalarlyIntegrable.sub (hf : IsWeakStarScalarlyIntegrable f μ)
    (hg : IsWeakStarScalarlyIntegrable g μ) : IsWeakStarScalarlyIntegrable (f - g) μ :=
  fun x ↦ (funext fun t ↦ WeakDual.sub_apply' (f t) (g t) x).symm ▸ (hf x).sub (hg x)

/-- Constant real scalar multiple of a weak-$*$ scalarly integrable map is weak-$*$ scalarly
integrable. -/
lemma IsWeakStarScalarlyIntegrable.const_smul (hf : IsWeakStarScalarlyIntegrable f μ) (c : ℝ) :
    IsWeakStarScalarlyIntegrable (fun t ↦ c • f t) μ :=
  fun x ↦ (funext fun t ↦ WeakDual.smul_apply' c (f t) x).symm ▸ (hf x).const_mul c

/-- Restricting a weak-$*$ scalarly integrable map to any subset preserves weak-$*$ scalar
integrability. -/
lemma IsWeakStarScalarlyIntegrable.restrict (hf : IsWeakStarScalarlyIntegrable f μ) {s : Set α} :
    IsWeakStarScalarlyIntegrable f (μ.restrict s) := fun x ↦ (hf x).integrableOn

/-- Indicator of a weak-$*$ scalarly integrable map on a measurable set is weak-$*$ scalarly
integrable. -/
lemma IsWeakStarScalarlyIntegrable.indicator (hf : IsWeakStarScalarlyIntegrable f μ) {s : Set α}
    (hs : MeasurableSet s) : IsWeakStarScalarlyIntegrable (s.indicator f) μ := fun x ↦
  (show (fun t ↦ s.indicator f t x) = s.indicator (fun t ↦ f t x) from
    funext fun t ↦ by by_cases ht : t ∈ s <;> simp [ht]) ▸ (hf x).indicator hs

/-- On a finite measure space, every constant map into `WeakDual ℝ E` is weak-$*$ scalarly
integrable. -/
lemma isWeakStarScalarlyIntegrable_const [IsFiniteMeasure μ] (xStar : WeakDual ℝ E) :
    IsWeakStarScalarlyIntegrable (fun _ : α ↦ xStar) μ := fun x ↦ integrable_const (xStar x)

end TopologicalVectorSpace

variable {α E : Type*} [MeasurableSpace α]

/-- Any weak-$*$ scalarly measurable $f : \alpha \to E^*$ with integrable dual norm is weak-$*$
scalarly integrable. -/
theorem IsWeakStarScalarlyMeasurable.isWeakStarScalarlyIntegrable_of_integrable_norm
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : α → WeakDual ℝ E} {μ : Measure α}
    (hf_meas : IsWeakStarScalarlyMeasurable f)
    (hf_norm : Integrable (fun t ↦ ‖WeakDual.toStrongDual (f t)‖) μ) :
    IsWeakStarScalarlyIntegrable f μ := fun x ↦
  (hf_norm.mul_const ‖x‖).mono' (hf_meas x).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ (WeakDual.toStrongDual (f t)).le_opNorm x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f g : α → WeakDual ℝ E}
  {s t : Set α}

/-- The linear map $E \to L^1(\mu)$ sending $x \in E$ to $[t \mapsto f(t)(x)]_{L^1(\mu)}$. -/
noncomputable def gelfandIntegrableLinearMap (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) : E →ₗ[ℝ] Lp ℝ 1 μ where
  toFun x := (memLp_one_iff_integrable.mpr (hf x)).toLp (fun t ↦ f t x)
  map_add' x y := by
    let h (z : E) := memLp_one_iff_integrable.mpr (hf z); rw [Lp.ext_iff]
    filter_upwards [(h (x + y)).coeFn_toLp, Lp.coeFn_add ((h x).toLp _) ((h y).toLp _),
      (h x).coeFn_toLp, (h y).coeFn_toLp] with t hxy hadd hx hy
    rw [hxy, hadd, Pi.add_apply, hx, hy, map_add]
  map_smul' c x := by
    let h (z : E) := memLp_one_iff_integrable.mpr (hf z); rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [(h (c • x)).coeFn_toLp, Lp.coeFn_smul c ((h x).toLp _),
      (h x).coeFn_toLp] with t hcx hsmul hx
    rw [hcx, hsmul, Pi.smul_apply, hx, map_smul]

/-- Pointwise evaluation of `MeasureTheory.gelfandIntegrableLinearMap`. -/
@[simp, grind =] lemma gelfandIntegrableLinearMap_apply (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) (x : E) :
    gelfandIntegrableLinearMap f hf x =
      (memLp_one_iff_integrable.mpr (hf x)).toLp (fun t ↦ f t x) := rfl

/-- Function-level definitional equation for `MeasureTheory.gelfandIntegrableLinearMap`. -/
lemma gelfandIntegrableLinearMap_def (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) :
    ⇑(gelfandIntegrableLinearMap f hf) =
      fun x ↦ (memLp_one_iff_integrable.mpr (hf x)).toLp (fun t ↦ f t x) := rfl

private lemma aeEq_of_forall_denseSeq_aeEq [TopologicalSpace.SeparableSpace E]
    (hseq : ∀ n : ℕ, (fun t ↦ f t (TopologicalSpace.denseSeq E n)) =ᵐ[μ]
      fun t ↦ g t (TopologicalSpace.denseSeq E n)) : f =ᵐ[μ] g := by
  filter_upwards [ae_all_iff.mpr hseq] with t ht
  exact DFunLike.ext' <| (map_continuous (f t)).ext_on (TopologicalSpace.denseRange_denseSeq E)
    (map_continuous (g t)) (Set.eqOn_range.mpr (funext ht))

variable [CompleteSpace E]

/-- By the sequential closed graph theorem, for any Banach space $E$ and weak-$*$ scalarly
integrable $f : \alpha \to E^*$, $x \mapsto [f(\cdot)(x)]_{L^1(\mu)}$ is a bounded operator. -/
noncomputable def gelfandIntegrableOperator (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) : E →L[ℝ] Lp ℝ 1 μ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := gelfandIntegrableLinearMap f hf) fun u x _ hu hy ↦ by
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have h_toLp (k : ℕ) : (gelfandIntegrableLinearMap f hf (u (φ k)) : α → ℝ) =ᵐ[μ]
        fun t ↦ f t (u (φ k)) := (memLp_one_iff_integrable.mpr (hf (u (φ k)))).coeFn_toLp
    rw [Lp.ext_iff]
    filter_upwards [hφ_ae, ae_all_iff.mpr h_toLp,
      (memLp_one_iff_integrable.mpr (hf x)).coeFn_toLp] with t ht_y ht_u ht_x
    exact tendsto_nhds_unique (ht_y.congr fun k ↦ ht_u k) (ht_x.symm ▸
      (((WeakDual.toStrongDual (f t)).continuous.tendsto x).comp (hu.comp hφ_mono.tendsto_atTop)))

/-- Pointwise evaluation of `MeasureTheory.gelfandIntegrableOperator`. -/
@[simp, grind =] lemma gelfandIntegrableOperator_apply (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) (x : E) :
    gelfandIntegrableOperator f hf x =
      (memLp_one_iff_integrable.mpr (hf x)).toLp (fun t ↦ f t x) := rfl

/-- Underlying linear map of `MeasureTheory.gelfandIntegrableOperator`. -/
lemma gelfandIntegrableOperator_def (f : α → WeakDual ℝ E)
    (hf : IsWeakStarScalarlyIntegrable f μ) :
    (gelfandIntegrableOperator f hf).toLinearMap = gelfandIntegrableLinearMap f hf := rfl

/-- The bounded Gelfand operator $T_f : E \to_{L[\mathbb{R}]} L^1(\mu)$, equal to
`gelfandIntegrableOperator f hf` when $f$ is weak-$*$ scalarly integrable and $0$ otherwise. -/
noncomputable def gelfandOperator (μ : Measure α) (f : α → WeakDual ℝ E) : E →L[ℝ] Lp ℝ 1 μ := by
  classical
  exact if hf : IsWeakStarScalarlyIntegrable f μ then gelfandIntegrableOperator f hf else 0

/-- For weak-$*$ scalarly integrable `f`, `gelfandOperator μ f` equals
`gelfandIntegrableOperator f hf`. -/
lemma gelfandOperator_eq_of_isWeakStarScalarlyIntegrable (hf : IsWeakStarScalarlyIntegrable f μ) :
    gelfandOperator μ f = gelfandIntegrableOperator f hf := by
  classical simp only [gelfandOperator, hf, ↓reduceDIte]

/-- For non-weak-$*$ scalarly integrable `f`, `gelfandOperator μ f` defaults to `0`. -/
lemma gelfandOperator_eq_zero_of_not_isWeakStarScalarlyIntegrable
    (hf : ¬ IsWeakStarScalarlyIntegrable f μ) : gelfandOperator μ f = 0 := by
  classical simp only [gelfandOperator, hf, ↓reduceDIte]

/-- For weak-$*$ scalarly integrable `f`, `gelfandOperator μ f x` agrees `μ`-a.e. with
`fun t ↦ f t x`. -/
lemma gelfandOperator_coeFn_ae (hf : IsWeakStarScalarlyIntegrable f μ) (x : E) :
    (gelfandOperator μ f x : α → ℝ) =ᵐ[μ] fun t ↦ f t x := by
  rw [gelfandOperator_eq_of_isWeakStarScalarlyIntegrable hf]
  exact (memLp_one_iff_integrable.mpr (hf x)).coeFn_toLp

/-- The $L^1(\mu)$ norm of `gelfandOperator μ f x` equals $\int |f(t)(x)|\,d\mu(t)$. -/
lemma integral_abs_apply_eq_norm_gelfandOperator (hf : IsWeakStarScalarlyIntegrable f μ) (x : E) :
    ∫ t, |f t x| ∂μ = ‖gelfandOperator μ f x‖ := by
  rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
  filter_upwards [gelfandOperator_coeFn_ae hf x] with t ht; rw [ht, Real.norm_eq_abs]

/-- Scalar $L^1$ bound $\int |f(t)(x)|\,d\mu(t) \le \|T_f\|\,\|x\|$ from the Gelfand operator. -/
lemma integral_abs_apply_le_opNorm_gelfandOperator (hf : IsWeakStarScalarlyIntegrable f μ)
    (x : E) : ∫ t, |f t x| ∂μ ≤ ‖gelfandOperator μ f‖ * ‖x‖ :=
  (integral_abs_apply_eq_norm_gelfandOperator hf x).trans_le ((gelfandOperator μ f).le_opNorm x)

/-- The Gelfand integral $\int f\,d\mu \in E^*$ in `WeakDual ℝ E`, characterized for weak-$*$
scalarly integrable $f$ by $(\int f\,d\mu)(x) = \int f(t)(x)\,d\mu(t)$ ($x \in E$), else $0$. -/
noncomputable def gelfandIntegral (μ : Measure α) (f : α → WeakDual ℝ E) : WeakDual ℝ E := by
  classical
  exact if hf : IsWeakStarScalarlyIntegrable f μ then
    StrongDual.toWeakDual <| LinearMap.mkContinuous
      { toFun := fun x ↦ ∫ t, f t x ∂μ
        map_add' := fun x y ↦ (funext fun t ↦ map_add (f t) x y) ▸ integral_add (hf x) (hf y)
        map_smul' := fun c x ↦ by
          simp_rw [map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ }
      ‖gelfandOperator μ f‖ fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_integral_le_integral_abs.trans (integral_abs_apply_le_opNorm_gelfandOperator hf x))
  else 0

/-- Evaluating `gelfandIntegral μ f` at $x \in E$ computes $\int f(t)(x)\,d\mu(t)$. -/
theorem gelfandIntegral_apply (hf : IsWeakStarScalarlyIntegrable f μ) (x : E) :
    gelfandIntegral μ f x = ∫ t, f t x ∂μ := by
  classical simp only [gelfandIntegral, hf, ↓reduceDIte]; rfl

/-- For non-weak-$*$ scalarly integrable `f`, `gelfandIntegral μ f` defaults to `0`. -/
lemma gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable
    (hf : ¬ IsWeakStarScalarlyIntegrable f μ) : gelfandIntegral μ f = 0 := by
  classical simp only [gelfandIntegral, hf, ↓reduceDIte]

/-- Existence and uniqueness of the Gelfand integral on the dual of a Banach space $E$. -/
theorem existsUnique_weakDual_apply_eq_integral (hf : IsWeakStarScalarlyIntegrable f μ) :
    ∃! xStar : WeakDual ℝ E, ∀ x : E, xStar x = ∫ t, f t x ∂μ :=
  ⟨gelfandIntegral μ f, gelfandIntegral_apply hf, fun _ hy ↦
    WeakDual.ext fun x ↦ (hy x).trans (gelfandIntegral_apply hf x).symm⟩

/-- The dual norm of `gelfandIntegral μ f` is bounded above by `‖gelfandOperator μ f‖`. -/
theorem norm_toStrongDual_gelfandIntegral_le_opNorm (μ : Measure α) (f : α → WeakDual ℝ E) :
    ‖WeakDual.toStrongDual (gelfandIntegral μ f)‖ ≤ ‖gelfandOperator μ f‖ := by
  classical
  by_cases hf : IsWeakStarScalarlyIntegrable f μ
  · simp only [gelfandIntegral, hf, ↓reduceDIte, StrongDual.toStrongDual_toWeakDual]
    exact LinearMap.mkContinuous_norm_le _ (gelfandOperator μ f).opNorm_nonneg _
  · rw [gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable hf, map_zero, norm_zero]
    exact (gelfandOperator μ f).opNorm_nonneg

/-- When $t \mapsto \|f(t)\|_{E^*}$ is integrable, `‖gelfandOperator μ f‖ ≤ ∫ t, ‖f t‖ ∂μ`. -/
theorem opNorm_gelfandOperator_le_integral_norm
    (hf_norm : Integrable (fun t ↦ ‖WeakDual.toStrongDual (f t)‖) μ) :
    ‖gelfandOperator μ f‖ ≤ ∫ t, ‖WeakDual.toStrongDual (f t)‖ ∂μ := by
  by_cases hf : IsWeakStarScalarlyIntegrable f μ
  · refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
    rw [← integral_abs_apply_eq_norm_gelfandOperator hf x, ← integral_mul_const]
    exact integral_mono_ae (hf x).abs (hf_norm.mul_const ‖x‖)
      (Eventually.of_forall fun t ↦ (WeakDual.toStrongDual (f t)).le_opNorm x)
  · rw [gelfandOperator_eq_zero_of_not_isWeakStarScalarlyIntegrable hf, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Dual-norm triangle inequality: $\|\int f\,d\mu\|_{E^*} \le \int \|f(t)\|_{E^*}\,d\mu(t)$. -/
theorem norm_toStrongDual_gelfandIntegral_le_integral_norm
    (hf_norm : Integrable (fun t ↦ ‖WeakDual.toStrongDual (f t)‖) μ) :
    ‖WeakDual.toStrongDual (gelfandIntegral μ f)‖ ≤ ∫ t, ‖WeakDual.toStrongDual (f t)‖ ∂μ :=
  (norm_toStrongDual_gelfandIntegral_le_opNorm μ f).trans
    (opNorm_gelfandOperator_le_integral_norm hf_norm)

/-- The Gelfand integral of the zero map is `0`. -/
@[simp, grind =] lemma gelfandIntegral_zero (μ : Measure α) :
    gelfandIntegral μ (0 : α → WeakDual ℝ E) = 0 := by
  ext x; simp [gelfandIntegral_apply (isWeakStarScalarlyIntegrable_zero μ)]

/-- Additivity of `MeasureTheory.gelfandIntegral` on weak-$*$ scalarly integrable maps. -/
lemma gelfandIntegral_add (hf : IsWeakStarScalarlyIntegrable f μ)
    (hg : IsWeakStarScalarlyIntegrable g μ) :
    gelfandIntegral μ (f + g) = gelfandIntegral μ f + gelfandIntegral μ g := by
  ext x; simpa [gelfandIntegral_apply (hf.add hg), gelfandIntegral_apply hf,
    gelfandIntegral_apply hg, WeakDual.add_apply'] using integral_add (hf x) (hg x)

/-- Negation commutes with `MeasureTheory.gelfandIntegral` on weak-$*$ scalarly integrable maps. -/
lemma gelfandIntegral_neg (hf : IsWeakStarScalarlyIntegrable f μ) :
    gelfandIntegral μ (-f) = -gelfandIntegral μ f := by
  ext x; simpa [gelfandIntegral_apply hf.neg, gelfandIntegral_apply hf, WeakDual.neg_apply'] using
    integral_neg (fun t ↦ f t x)

/-- Subtraction commutes with `MeasureTheory.gelfandIntegral` on weak-$*$ scalarly integrable
maps. -/
lemma gelfandIntegral_sub (hf : IsWeakStarScalarlyIntegrable f μ)
    (hg : IsWeakStarScalarlyIntegrable g μ) :
    gelfandIntegral μ (f - g) = gelfandIntegral μ f - gelfandIntegral μ g := by
  ext x; simpa [gelfandIntegral_apply (hf.sub hg), gelfandIntegral_apply hf,
    gelfandIntegral_apply hg, WeakDual.sub_apply'] using integral_sub (hf x) (hg x)

/-- Real scalar multiplication commutes with `MeasureTheory.gelfandIntegral` on weak-$*$ scalarly
integrable maps. -/
lemma gelfandIntegral_const_smul (hf : IsWeakStarScalarlyIntegrable f μ) (c : ℝ) :
    gelfandIntegral μ (fun t ↦ c • f t) = c • gelfandIntegral μ f := by
  ext x; simpa [gelfandIntegral_apply (hf.const_smul c), gelfandIntegral_apply hf,
    WeakDual.smul_apply'] using integral_const_mul c (fun t ↦ f t x)

/-- The set Gelfand integral $\int_s f\,d\mu \in E^*$ over $s \subseteq \alpha$, defined as
`gelfandIntegral (μ.restrict s) f`. -/
noncomputable def setGelfandIntegral (μ : Measure α) (f : α → WeakDual ℝ E) (s : Set α) :
    WeakDual ℝ E := gelfandIntegral (μ.restrict s) f

/-- Definitional equation for `MeasureTheory.setGelfandIntegral`. -/
lemma setGelfandIntegral_def (μ : Measure α) (f : α → WeakDual ℝ E) (s : Set α) :
    setGelfandIntegral μ f s = gelfandIntegral (μ.restrict s) f := rfl

/-- Evaluation of `setGelfandIntegral` at $x \in E$. -/
lemma setGelfandIntegral_apply (hf : IsWeakStarScalarlyIntegrable f (μ.restrict s)) (x : E) :
    setGelfandIntegral μ f s x = ∫ t in s, f t x ∂μ := gelfandIntegral_apply hf x

/-- Existence and uniqueness of the set Gelfand integral over $s \subseteq \alpha$. -/
theorem existsUnique_weakDual_apply_eq_setIntegral
    (hf : IsWeakStarScalarlyIntegrable f (μ.restrict s)) :
    ∃! xStar : WeakDual ℝ E, ∀ x : E, xStar x = ∫ t in s, f t x ∂μ :=
  existsUnique_weakDual_apply_eq_integral hf

/-- Every weak-$*$ scalarly integrable map $f : \alpha \to E^*$ is Gelfand integrable over $s$. -/
theorem IsWeakStarScalarlyIntegrable.existsUnique_weakDual_apply_eq_setIntegral
    (hf : IsWeakStarScalarlyIntegrable f μ) (s : Set α) :
    ∃! xStar : WeakDual ℝ E, ∀ x : E, xStar x = ∫ t in s, f t x ∂μ :=
  MeasureTheory.existsUnique_weakDual_apply_eq_setIntegral hf.restrict

/-- The set Gelfand integral over `Set.univ` equals `MeasureTheory.gelfandIntegral`. -/
@[simp, grind =] lemma setGelfandIntegral_univ (μ : Measure α) (f : α → WeakDual ℝ E) :
    setGelfandIntegral μ f univ = gelfandIntegral μ f := by
  rw [setGelfandIntegral, Measure.restrict_univ]

/-- The set Gelfand integral vanishes on $\mu$-null sets. -/
theorem setGelfandIntegral_of_measure_eq_zero (f : α → WeakDual ℝ E) (hs : μ s = 0) :
    setGelfandIntegral μ f s = 0 := by
  rw [setGelfandIntegral, Measure.restrict_eq_zero.mpr hs]
  have hf0 : IsWeakStarScalarlyIntegrable f (0 : Measure α) := fun _ ↦ integrable_zero_measure
  ext x; simp [gelfandIntegral_apply hf0]

/-- The set Gelfand integral over the empty set is `0`. -/
@[simp, grind =] lemma setGelfandIntegral_empty (μ : Measure α) (f : α → WeakDual ℝ E) :
    setGelfandIntegral μ f ∅ = 0 := setGelfandIntegral_of_measure_eq_zero f measure_empty

/-- Finite additivity of `setGelfandIntegral` over disjoint sets. -/
theorem setGelfandIntegral_union (hd : Disjoint s t) (ht : MeasurableSet t)
    (hfs : IsWeakStarScalarlyIntegrable f (μ.restrict s))
    (hft : IsWeakStarScalarlyIntegrable f (μ.restrict t)) :
    setGelfandIntegral μ f (s ∪ t) = setGelfandIntegral μ f s + setGelfandIntegral μ f t := by
  have hfst : IsWeakStarScalarlyIntegrable f (μ.restrict (s ∪ t)) :=
    fun x ↦ IntegrableOn.union (hfs x) (hft x)
  ext x; rw [setGelfandIntegral_apply hfst x, WeakDual.add_apply', setGelfandIntegral_apply hfs x,
    setGelfandIntegral_apply hft x, setIntegral_union hd ht (hfs x) (hft x)]

/-- Countable additivity of `setGelfandIntegral` in `WeakDual ℝ E` on pairwise disjoint measurable
sets. -/
theorem hasSum_setGelfandIntegral_iUnion {ι : Type*} [Countable ι] {s : ι → Set α}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hf : IsWeakStarScalarlyIntegrable f (μ.restrict (⋃ i, s i))) :
    HasSum (fun i ↦ setGelfandIntegral μ f (s i)) (setGelfandIntegral μ f (⋃ i, s i)) := by
  have hemb : Topology.IsEmbedding (DFunLike.coe : WeakDual ℝ E → E → ℝ) :=
    DFunLike.coe_injective.isEmbedding_induced
  rw [HasSum, hemb.tendsto_nhds_iff, tendsto_pi_nhds]; intro x
  have hfi (i : ι) : IsWeakStarScalarlyIntegrable f (μ.restrict (s i)) :=
    fun y ↦ (hf y).mono_measure (Measure.restrict_mono (subset_iUnion s i) le_rfl)
  have hsum (F : Finset ι) : (∑ i ∈ F, setGelfandIntegral μ f (s i)) x =
      ∑ i ∈ F, ∫ t in s i, f t x ∂μ := by
    rw [← WeakDual.eval_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ setGelfandIntegral_apply (hfi i) x
  simpa only [HasSum, Function.comp_def, hsum, setGelfandIntegral_apply hf x] using
    hasSum_integral_iUnion hm hd (hf x)

/-- Maps that agree `μ`-a.e. have the same set Gelfand integral over every subset `s`. -/
lemma setGelfandIntegral_congr_ae (h : f =ᵐ[μ] g) (s : Set α) :
    setGelfandIntegral μ f s = setGelfandIntegral μ g s := by
  have hs : f =ᵐ[μ.restrict s] g := ae_restrict_of_ae h
  have hint_iff : IsWeakStarScalarlyIntegrable f (μ.restrict s) ↔
      IsWeakStarScalarlyIntegrable g (μ.restrict s) :=
    forall_congr' fun x ↦ integrable_congr (hs.mono fun _ ht ↦ congr_arg (· x) ht)
  by_cases hfs : IsWeakStarScalarlyIntegrable f (μ.restrict s)
  · ext x; rw [setGelfandIntegral_apply hfs x, setGelfandIntegral_apply (hint_iff.mp hfs) x]
    exact integral_congr_ae (hs.mono fun _ ht ↦ congr_arg (· x) ht)
  · rw [setGelfandIntegral, setGelfandIntegral,
      gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable hfs,
      gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable (mt hint_iff.mpr hfs)]

/-- When $E$ is a separable Banach space, weak-$*$ scalarly integrable maps $f, g : \alpha \to E^*$
have equal set Gelfand integrals over all measurable sets if and only if $f = g$ $\mu$-a.e. -/
theorem forall_measurableSet_setGelfandIntegral_eq_iff_aeEq [TopologicalSpace.SeparableSpace E]
    (hf : IsWeakStarScalarlyIntegrable f μ) (hg : IsWeakStarScalarlyIntegrable g μ) :
    (∀ s, MeasurableSet s → setGelfandIntegral μ f s = setGelfandIntegral μ g s) ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ aeEq_of_forall_denseSeq_aeEq fun n ↦ ?_,
    fun h _ _ ↦ setGelfandIntegral_congr_ae h _⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hf _) (hg _) fun s hs _ ↦ ?_
  have h_eq := congr_arg (· (TopologicalSpace.denseSeq E n)) (h s hs)
  rwa [setGelfandIntegral_apply hf.restrict, setGelfandIntegral_apply hg.restrict] at h_eq

/-- On a $\sigma$-finite measure space with separable Banach $E$, maps weak-$*$ scalarly integrable
on all finite-measure measurable sets agree $\mu$-a.e. iff their set Gelfand integrals agree. -/
theorem forall_measurableSet_lt_top_setGelfandIntegral_eq_iff_aeEq
    [TopologicalSpace.SeparableSpace E] [SigmaFinite μ]
    (hf : ∀ s, MeasurableSet s → μ s < ∞ → IsWeakStarScalarlyIntegrable f (μ.restrict s))
    (hg : ∀ s, MeasurableSet s → μ s < ∞ → IsWeakStarScalarlyIntegrable g (μ.restrict s)) :
    (∀ s, MeasurableSet s → μ s < ∞ → setGelfandIntegral μ f s = setGelfandIntegral μ g s) ↔
      f =ᵐ[μ] g := by
  refine ⟨fun h ↦ aeEq_of_forall_denseSeq_aeEq fun n ↦ ?_,
    fun h s _ _ ↦ setGelfandIntegral_congr_ae h s⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs ↦ hf s hs hμs _) (fun s hs hμs ↦ hg s hs hμs _) fun s hs hμs ↦ ?_
  have h_eq := congr_arg (· (TopologicalSpace.denseSeq E n)) (h s hs hμs)
  rwa [setGelfandIntegral_apply (hf s hs hμs), setGelfandIntegral_apply (hg s hs hμs)] at h_eq

end MeasureTheory

/-- **Weak-$*$ Closed Convex Mean-Value Theorem**: if $K \subseteq E^*$ is weak-$*$ closed and
convex in the dual of a Banach space $E$, $0 < \mu(A) < \infty$, $f$ is weak-$*$ scalarly
integrable on $A$, and $f(t) \in K$ for $\mu|_A$-a.e. $t$, then
$\mu(A)^{-1} \int_A f\,d\mu \in K$. -/
theorem WeakDual.smul_setGelfandIntegral_mem_of_isClosed_of_convex {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {f : α → WeakDual ℝ E} {K : Set (WeakDual ℝ E)} {A : Set α}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hμA_zero : μ A ≠ 0) (hμA_top : μ A ≠ ∞)
    (hf : IsWeakStarScalarlyIntegrable f (μ.restrict A)) (hfK : ∀ᵐ t ∂(μ.restrict A), f t ∈ K) :
    (μ.real A)⁻¹ • setGelfandIntegral μ f A ∈ K := by
  by_contra hyK
  obtain ⟨Λ, u, hy_lt, hu_lt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hyK
  obtain ⟨x, rfl⟩ := WeakDual.exists_eq_eval Λ
  rw [WeakDual.eval_apply, WeakDual.smul_apply', setGelfandIntegral_apply hf x] at hy_lt
  have : IsFiniteMeasure (μ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμA_top.lt_top⟩
  have hμ_pos : 0 < μ.real A := ENNReal.toReal_pos hμA_zero hμA_top
  have hint_le : ∫ _ in A, u ∂μ ≤ ∫ t in A, f t x ∂μ :=
    integral_mono_ae (integrable_const u) (hf x) (hfK.mono fun t ht ↦ (hu_lt _ ht).le)
  rw [setIntegral_const, smul_eq_mul] at hint_le
  exact hy_lt.not_ge ((le_inv_mul_iff₀ hμ_pos).mpr (mul_comm (μ.real A) u ▸ hint_le))

/-- On a probability space, if $K \subseteq E^*$ is weak-$*$ closed and convex in the dual of a
Banach space $E$, $f$ is weak-$*$ scalarly integrable, and $f(t) \in K$ $\mu$-a.e., then
$\int f\,d\mu \in K$. -/
theorem WeakDual.gelfandIntegral_mem_of_isClosed_of_convex {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → WeakDual ℝ E} {K : Set (WeakDual ℝ E)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hf : IsWeakStarScalarlyIntegrable f μ)
    (hfK : ∀ᵐ t ∂μ, f t ∈ K) : gelfandIntegral μ f ∈ K := by
  simpa [probReal_univ] using WeakDual.smul_setGelfandIntegral_mem_of_isClosed_of_convex (A := univ)
    hK_closed hK_conv (by simp) (measure_ne_top μ univ) (by rwa [Measure.restrict_univ])
    (by rwa [Measure.restrict_univ])

end GelfandIntegration

section Witnesses

open Set Filter MeasureTheory
open scoped ENNReal

private lemma not_aeEq_zero_restrict_Icc_of_ne_zero_on_Ioc {f : ℝ → WeakDual ℝ ℝ}
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t 1 ≠ 0) : ¬ f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  intro hae
  have hle : volume (Ioc (0 : ℝ) 1) ≤ (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | f t ≠ 0} := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono fun t ht ↦ ⟨fun h0 ↦ hf t ht
      (by simpa [WeakDual.zero_apply'] using congr_arg (· 1) h0), Ioc_subset_Icc_self ht⟩
  have hnull : volume (Ioc (0 : ℝ) 1) = 0 := le_bot_iff.mp (hle.trans_eq (ae_iff.mp hae))
  rw [Real.volume_Ioc] at hnull; norm_num at hnull

/-- Positive non-vacuity witness: on $[0, 1]$ with restricted Lebesgue measure, there exists an
a.e.-nonzero weak-$*$ scalarly measurable map into `WeakDual ℝ ℝ`. -/
theorem MeasureTheory.exists_isWeakStarScalarlyMeasurable_restrict_Icc :
    ∃ f : ℝ → WeakDual ℝ ℝ, ¬ f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 ∧
      IsWeakStarScalarlyMeasurable f := by
  let idWeak : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨fun t ↦ t • idWeak, ⟨not_aeEq_zero_restrict_Icc_of_ne_zero_on_Ioc fun t ht ↦ ?_,
    (isWeakStarScalarlyMeasurable_const idWeak).smul measurable_id⟩⟩
  simpa [WeakDual.smul_apply', idWeak] using ht.1.ne'

/-- Negative non-tautology witness: on $(\mathbb{R}, \{\emptyset, \mathbb{R}\})$,
$t \mapsto t \cdot \mathrm{id}_{\mathbb{R}}$ is not weak-$*$ scalarly measurable. -/
theorem MeasureTheory.not_isWeakStarScalarlyMeasurable_id_bot :
    ¬ @IsWeakStarScalarlyMeasurable ℝ ℝ ⊥ _ _ _
      (fun t ↦ t • StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)) := fun hf ↦ by
  have hm : @Measurable ℝ ℝ ⊥ _ (fun t : ℝ ↦ t * 1) := by simpa [WeakDual.smul_apply'] using hf 1
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hm (measurableSet_singleton (0 : ℝ))) with h | h
  · exact Set.eq_empty_iff_forall_notMem.mp h 0 (by simp)
  · have h1 : (1 : ℝ) ∈ (fun t : ℝ ↦ t * 1) ⁻¹' {0} := h.symm ▸ Set.mem_univ 1
    norm_num at h1

/-- Existential negative witness for `MeasureTheory.IsWeakStarScalarlyMeasurable`. -/
theorem MeasureTheory.exists_not_isWeakStarScalarlyMeasurable :
    ∃ (α : Type) (m : MeasurableSpace α) (f : α → WeakDual ℝ ℝ),
      Nontrivial α ∧ ¬ @IsWeakStarScalarlyMeasurable α ℝ m _ _ _ f :=
  ⟨ℝ, ⊥, fun t ↦ t • StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ),
    inferInstance, not_isWeakStarScalarlyMeasurable_id_bot⟩

/-- Positive non-vacuity witness: on $[0, 1]$ with restricted Lebesgue measure, the constant
identity functional in `WeakDual ℝ ℝ` is a.e.-nonzero and weak-$*$ scalarly integrable. -/
theorem MeasureTheory.exists_isWeakStarScalarlyIntegrable_restrict_Icc :
    ∃ f : ℝ → WeakDual ℝ ℝ, ¬ f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 ∧
      IsWeakStarScalarlyIntegrable f (volume.restrict (Icc (0 : ℝ) 1)) := by
  let idWeak : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact ⟨fun _ ↦ idWeak, not_aeEq_zero_restrict_Icc_of_ne_zero_on_Ioc fun _ _ ↦ by simp [idWeak],
    isWeakStarScalarlyIntegrable_const idWeak⟩

/-- Negative non-tautology witness: on $(\mathbb{R}, \lambda)$, the constant identity functional in
`WeakDual ℝ ℝ` is not weak-$*$ scalarly integrable. -/
theorem MeasureTheory.not_isWeakStarScalarlyIntegrable_const_volume :
    ¬ IsWeakStarScalarlyIntegrable
      (fun _ : ℝ ↦ StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)) volume := fun hf ↦ by
  rcases (integrable_const_iff (c := (1 : ℝ))).mp (hf 1) with h1 | hvol
  · norm_num at h1
  · have hlt : volume (univ : Set ℝ) < ⊤ := hvol.measure_univ_lt_top
    rw [Real.volume_univ] at hlt; exact lt_irrefl _ hlt

/-- Existential negative witness for `MeasureTheory.IsWeakStarScalarlyIntegrable`. -/
theorem MeasureTheory.exists_not_isWeakStarScalarlyIntegrable :
    ∃ f : ℝ → WeakDual ℝ ℝ, ¬ IsWeakStarScalarlyIntegrable f volume :=
  ⟨fun _ ↦ StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ),
    not_isWeakStarScalarlyIntegrable_const_volume⟩

end Witnesses
