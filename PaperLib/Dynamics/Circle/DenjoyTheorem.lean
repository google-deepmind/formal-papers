module

public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.Dynamics.Circle.HomeomorphLift
public import PaperLib.Dynamics.Circle.PoincareSemiconjugacy
public import PaperLib.Dynamics.Circle.SmoothDiffeoMetric
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Dynamics.Circle.ExpandingErgodic
import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Circle.IrrationalRotationConjugacy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Unique Ergodicity, Denjoy's Distortion Inequality, and Denjoy's $C^2$ Conjugacy Theorem

This module proves unconditionally under standard Lean axioms the measure-theoretic uniqueness of
invariant probability measures for irrational circle rotations and topologically conjugate maps,
together with Denjoy's bounded distortion inequality and Denjoy's $C^2$ topological conjugacy
theorem on `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$):

1. **Unique ergodicity of irrational rotations and conjugate circle maps**: every Borel probability
   measure on `UnitAddCircle` invariant under `Dynamics.circleRotation α` ($\alpha \notin
   \mathbb{Q}$) coincides with `AddCircle.haarAddCircle`, and any circle map topologically
   conjugate to `Dynamics.circleRotation α` via $h : \mathbb{S} \simeq_t \mathbb{S}$ is uniquely
   ergodic and ergodic with respect to $h^{-1}_* \mu_{\mathbb{S}}$.
2. **Denjoy's bounded distortion inequality**: for a $C^2$ orientation-preserving degree-one circle
   lift $F : \mathbb{R} \to \mathbb{R}$ ($F(x + 1) = F(x) + 1$, $F'(x) > 0$), $\log F'$ is
   Lipschitz with constant `Dynamics.denjoyDistortionConst F` $= \sup_{[0,1]} |F'' / F'|$, giving
   $(F^N)'(x) / (F^N)'(y) \le \exp(M C)$ whenever $\sum_{k=0}^{N-1} (F^k(b) - F^k(a)) \le C$
   (and symmetrically for $F^{-1}$).
3. **Closest-return disjointness and Denjoy's $C^2$ theorem**: for irrational translation number
   $\alpha$, the $q_k$ open arcs between $F^j(x)$ and $F^{j - q_k}(x)$ ($0 \le j < q_k$) are
   pairwise disjoint modulo $1$, forcing $(F^{q_k})'(t) (F^{-q_k})'(t) \ge \exp(-M)$ everywhere,
   ruling out wandering intervals, and proving that every $C^2$ orientation-preserving circle
   diffeomorphism with irrational rotation number is topologically conjugate to the rigid rotation.

## Main declarations

- `Dynamics.eq_haarAddCircle_of_measurePreserving_circleRotation`,
  `Dynamics.isUniquelyErgodic_circleRotation`,
  `Dynamics.ergodic_circleRotation_haarAddCircle`,
  `Dynamics.unique_invariantMeasure_of_semiconj_irrational`,
  `Dynamics.isUniquelyErgodic_of_semiconj_irrational`,
  `Dynamics.ergodic_of_conj_circleRotation_irrational`: unique ergodicity and ergodicity for
  irrational rotations and topologically conjugate circle maps.
- `Dynamics.denjoyDistortionConst`, `Dynamics.denjoyDistortionConst_def`,
  `Dynamics.denjoyDistortionConst_nonneg`, `Dynamics.hasDerivAt_iterate_of_contDiff_two`,
  `Dynamics.deriv_iterate_pos_of_contDiff_two`, `Dynamics.denjoy_distortion_bound`,
  `Dynamics.denjoy_distortion_bound_inv`: Denjoy's distortion constant and derivative estimates.
- `Dynamics.haarAddCircle_circleIoo`, `Dynamics.sum_length_le_one_of_pairwiseDisjoint_circleIoo`,
  `Dynamics.pairwiseDisjoint_convergent_arcs`, `Dynamics.mul_deriv_iterate_convDen_ge`,
  `Dynamics.strictMono_poincareSemiconjLift_of_contDiff_two`,
  `Dynamics.denjoy_conjugate_circleRotation_of_contDiff_two`: arc-measure bounds, closest-return
  disjointness, and Denjoy's $C^2$ conjugacy theorem.

## Source correspondence

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Theorems 11.2.9 and 12.1.1.
- M.-R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. IHÉS 49 (1979), Ch. VI.

## References

* Philipp Kunde, *There is no complete numerical invariant for smooth conjugacy of circle
  diffeomorphisms*, arXiv:2209.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Part 1: Unique ergodicity of irrational rotations and conjugate maps -/

section UniqueErgodicity

private lemma addOrderOf_coe_eq_zero_of_irrational {α : ℝ} (hα : Irrational α) :
    addOrderOf (α : UnitAddCircle) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  intro n hn h0
  have hcoe : (((n : ℝ) * α : ℝ) : UnitAddCircle) = 0 := by
    simpa [AddCircle.coe_nsmul, nsmul_eq_mul] using h0
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  rw [zsmul_one] at hm
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrat : α = (m : ℝ) / (n : ℝ) :=
    eq_div_of_mul_eq (by exact_mod_cast hn.ne') (by linarith)
  exact (irrational_iff_ne_rational α).mp hα m n hn0 hrat

/-- Every Borel probability measure on `UnitAddCircle` invariant under an irrational rigid
rotation `circleRotation α` coincides with the normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem eq_haarAddCircle_of_measurePreserving_circleRotation {α : ℝ} (hα : Irrational α)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (circleRotation α) μ μ) :
    μ = AddCircle.haarAddCircle := by
  have hord : addOrderOf (α : UnitAddCircle) = 0 := addOrderOf_coe_eq_zero_of_irrational hα
  have hue : IsUniquelyErgodic ((α : UnitAddCircle) + ·) :=
    AddCircle.isUniquelyErgodic_add_left_iff.mpr hord
  have hmp' : MeasurePreserving ((α : UnitAddCircle) + ·) μ μ := by
    simpa only [circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft] using hmp
  calc
    μ = hue.uniqueErgodicMeasure := hue.eq_uniqueErgodicMeasure hmp' inferInstance
    _ = AddCircle.haarAddCircle := AddCircle.uniqueErgodicMeasure_add_left hue

/-- Every irrational rigid rotation `circleRotation α` is uniquely ergodic on `UnitAddCircle`. -/
theorem isUniquelyErgodic_circleRotation {α : ℝ} (hα : Irrational α) :
    IsUniquelyErgodic (circleRotation α) := by
  have hue : IsUniquelyErgodic ((α : UnitAddCircle) + ·) :=
    AddCircle.isUniquelyErgodic_add_left_iff.mpr (addOrderOf_coe_eq_zero_of_irrational hα)
  have hfn : ((α : UnitAddCircle) + ·) = circleRotation α := by
    rw [circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft]
  exact hfn ▸ hue

/-- Every irrational rigid rotation `circleRotation α` is ergodic with respect to
`AddCircle.haarAddCircle`. -/
theorem ergodic_circleRotation_haarAddCircle {α : ℝ} (hα : Irrational α) :
    Ergodic (circleRotation α) AddCircle.haarAddCircle := by
  have hfn : ((α : UnitAddCircle) + ·) = circleRotation α := by
    rw [circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft]
  rw [← hfn]
  exact AddCircle.ergodic_add_left_haarAddCircle.mpr (addOrderOf_coe_eq_zero_of_irrational hα)

/-- If a homeomorphism `h : UnitAddCircle ≃ₜ UnitAddCircle` conjugates `T` to an irrational rigid
rotation `circleRotation α`, then `Measure.map h.symm AddCircle.haarAddCircle` is the unique
`T`-invariant Borel probability measure on `UnitAddCircle`. -/
theorem unique_invariantMeasure_of_semiconj_irrational {T : UnitAddCircle → UnitAddCircle}
    {α : ℝ} (hα : Irrational α) {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem : Semiconj h T (circleRotation α)) :
    MeasurePreserving T (Measure.map h.symm AddCircle.haarAddCircle)
        (Measure.map h.symm AddCircle.haarAddCircle) ∧
      IsProbabilityMeasure (Measure.map h.symm AddCircle.haarAddCircle) ∧
      ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        μ = Measure.map h.symm AddCircle.haarAddCircle := by
  have hT_cont : Continuous T := by
    have heq : T = ⇑h.symm ∘ circleRotation α ∘ ⇑h := funext fun x ↦ by
      simp only [comp_apply, ← hsem.eq x, h.symm_apply_apply]
    rw [heq]
    exact h.symm.continuous.comp ((isOrientationPreservingCircleHomeo_circleRotation α).1.comp
      h.continuous)
  have hmp_rot : MeasurePreserving (circleRotation α) AddCircle.haarAddCircle
      AddCircle.haarAddCircle := by
    rw [circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft]
    exact measurePreserving_add_left AddCircle.haarAddCircle (α : UnitAddCircle)
  have hsem_symm : Semiconj (⇑h.symm) (circleRotation α) T := fun y ↦
    h.injective (by rw [h.apply_symm_apply, hsem.eq, h.apply_symm_apply])
  have hmp_h : MeasurePreserving (⇑h.symm) AddCircle.haarAddCircle
      (Measure.map h.symm AddCircle.haarAddCircle) :=
    ⟨h.symm.continuous.measurable, rfl⟩
  have hmp_T : MeasurePreserving T (Measure.map h.symm AddCircle.haarAddCircle)
      (Measure.map h.symm AddCircle.haarAddCircle) :=
    hmp_h.of_semiconj hmp_rot hsem_symm hT_cont.measurable
  refine ⟨hmp_T,
    (Measure.isProbabilityMeasure_map_iff h.symm.continuous.measurable.aemeasurable).mpr
      inferInstance, ?_⟩
  intro μ hμ_prob hμ_mp
  have hmp_h' : MeasurePreserving (⇑h) μ (μ.map h) := ⟨h.continuous.measurable, rfl⟩
  have hmp_map : MeasurePreserving (circleRotation α) (μ.map h) (μ.map h) :=
    hmp_h'.of_semiconj hμ_mp hsem
      (isOrientationPreservingCircleHomeo_circleRotation α).1.measurable
  have hprob_map : IsProbabilityMeasure (μ.map h) :=
    (Measure.isProbabilityMeasure_map_iff h.continuous.measurable.aemeasurable).mpr hμ_prob
  have heq : μ.map h = AddCircle.haarAddCircle :=
    @eq_haarAddCircle_of_measurePreserving_circleRotation α hα (μ.map h) hprob_map hmp_map
  calc
    μ = (μ.map h).map h.symm := by
      rw [Measure.map_map h.symm.continuous.measurable h.continuous.measurable]
      simp
    _ = AddCircle.haarAddCircle.map h.symm := by rw [heq]

/-- Every circle map topologically conjugate to an irrational rotation is uniquely ergodic. -/
theorem isUniquelyErgodic_of_semiconj_irrational {T : UnitAddCircle → UnitAddCircle}
    {α : ℝ} (hα : Irrational α) {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem : Semiconj h T (circleRotation α)) :
    IsUniquelyErgodic T :=
  (h.isUniquelyErgodic_iff_of_semiconj hsem).mpr (isUniquelyErgodic_circleRotation hα)

/-- If a homeomorphism `h : UnitAddCircle ≃ₜ UnitAddCircle` conjugates `T` to an irrational rigid
rotation `circleRotation α`, then `T` is ergodic with respect to
`Measure.map h.symm AddCircle.haarAddCircle`. -/
theorem ergodic_of_conj_circleRotation_irrational {T : UnitAddCircle → UnitAddCircle}
    {α : ℝ} (hα : Irrational α) {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem : Semiconj h T (circleRotation α)) :
    Ergodic T (Measure.map h.symm AddCircle.haarAddCircle) := by
  have heq : T = ⇑h.symm ∘ circleRotation α ∘ ⇑h := funext fun x ↦ by
    simp only [comp_apply, ← hsem.eq x, h.symm_apply_apply]
  rw [heq]
  have hmp : MeasurePreserving h.symm.toMeasurableEquiv AddCircle.haarAddCircle
      (Measure.map h.symm AddCircle.haarAddCircle) :=
    ⟨h.symm.continuous.measurable, rfl⟩
  have hT_eq : (⇑h.symm ∘ circleRotation α ∘ ⇑h) =
      (⇑h.symm.toMeasurableEquiv ∘ circleRotation α ∘ ⇑h.symm.toMeasurableEquiv.symm) := rfl
  rw [hT_eq]
  exact (hmp.ergodic_conjugate_iff (f := circleRotation α)).mpr
    (ergodic_circleRotation_haarAddCircle hα)

end UniqueErgodicity

/-! ### Part 2: Denjoy's bounded distortion inequality -/

section BoundedDistortion

/-- Denjoy's bounded distortion constant $M(F) = \sup_{x \in [0, 1]} |F''(x) / F'(x)|$ for a
real lift $F : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def denjoyDistortionConst (F : ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |iteratedDeriv 2 F x / deriv F x|) '' Set.Icc 0 1)

/-- Definitional unfolding of `Dynamics.denjoyDistortionConst`. -/
lemma denjoyDistortionConst_def (F : ℝ → ℝ) :
    denjoyDistortionConst F =
      sSup ((fun x : ℝ ↦ |iteratedDeriv 2 F x / deriv F x|) '' Set.Icc 0 1) := by
  unfold denjoyDistortionConst; rfl

/-- `Dynamics.denjoyDistortionConst F` is always nonnegative. -/
theorem denjoyDistortionConst_nonneg (F : ℝ → ℝ) : 0 ≤ denjoyDistortionConst F := by
  rw [denjoyDistortionConst_def]
  by_cases hb : BddAbove ((fun x : ℝ ↦ |iteratedDeriv 2 F x / deriv F x|) '' Set.Icc 0 1)
  · exact (abs_nonneg _).trans (le_csSup hb ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · simp [Real.sSup_of_not_bddAbove hb]

private lemma periodic_one_add_int {g : ℝ → ℝ} (hg : Periodic g 1) (t : ℝ) (k : ℤ) :
    g (t + k) = g t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hg (t + (m : ℤ)), ih]
  | pred m ih =>
    have h1 := hg (t + (-(m : ℤ) - 1 : ℤ))
    have heq : t + (-(m : ℤ) - 1 : ℤ) + 1 = t + (-(m : ℤ) : ℤ) := by push_cast; ring
    rw [heq, ih] at h1
    simpa [Int.cast_sub, Int.cast_neg, add_assoc] using h1.symm

private lemma periodic_deriv_of_add_one {F : ℝ → ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : Periodic (deriv F) 1 := by
  simpa only [iteratedDeriv_one] using
    periodic_iteratedDeriv_of_add_const (F := F) (c := 1) hper (i := 1) le_rfl

private lemma periodic_iteratedDeriv_two_of_add_one {F : ℝ → ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : Periodic (iteratedDeriv 2 F) 1 :=
  periodic_iteratedDeriv_of_add_const (F := F) (c := 1) hper (i := 2) (by norm_num)

private lemma periodic_div_iteratedDeriv_two {F : ℝ → ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) :
    Periodic (fun x : ℝ ↦ |iteratedDeriv 2 F x / deriv F x|) 1 := fun x ↦ by
  dsimp only
  rw [periodic_iteratedDeriv_two_of_add_one hper x, periodic_deriv_of_add_one hper x]

private lemma abs_iteratedDeriv_two_div_le_denjoyDistortionConst {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (x : ℝ) :
    |iteratedDeriv 2 F x / deriv F x| ≤ denjoyDistortionConst F := by
  let g : ℝ → ℝ := fun t ↦ |iteratedDeriv 2 F t / deriv F t|
  have hcont_d1 : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hcont_d2 : Continuous (iteratedDeriv 2 F) :=
    hF.continuous_iteratedDeriv 2 (by simp)
  have hg_cont : Continuous g :=
    (hcont_d2.div hcont_d1 (fun t ↦ (hderiv t).ne')).abs
  have hb : BddAbove (g '' Set.Icc 0 1) :=
    (isCompact_Icc.image hg_cont).bddAbove
  have hper_g : Periodic g 1 := periodic_div_iteratedDeriv_two hper
  have hfrac : g x = g (Int.fract x) := by
    have hsplit : x = Int.fract x + (⌊x⌋ : ℤ) := by rw [Int.fract]; ring
    nth_rw 1 [hsplit]
    exact periodic_one_add_int hper_g (Int.fract x) ⌊x⌋
  rw [denjoyDistortionConst_def]
  change g x ≤ sSup (g '' Set.Icc 0 1)
  rw [hfrac]
  exact le_csSup hb ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

private lemma hasDerivAt_log_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (deriv F t)) (iteratedDeriv 2 F x / deriv F x) x := by
  have hdiff_d1 : Differentiable ℝ (deriv F) := hF.differentiable_deriv_two
  have hd1 : HasDerivAt (deriv F) (iteratedDeriv 2 F x) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff_d1 x).hasDerivAt
  exact hd1.log (hderiv x).ne'

private lemma abs_log_deriv_sub_le {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) (x y : ℝ) :
    |Real.log (deriv F x) - Real.log (deriv F y)| ≤ denjoyDistortionConst F * |x - y| := by
  have hf : ∀ t ∈ (Set.univ : Set ℝ),
      DifferentiableAt ℝ (fun u ↦ Real.log (deriv F u)) t :=
    fun t _ ↦ (hasDerivAt_log_deriv hF hderiv t).differentiableAt
  have hbd : ∀ t ∈ (Set.univ : Set ℝ),
      ‖deriv (fun u ↦ Real.log (deriv F u)) t‖ ≤ denjoyDistortionConst F := by
    intro t _
    rw [(hasDerivAt_log_deriv hF hderiv t).deriv, Real.norm_eq_abs]
    exact abs_iteratedDeriv_two_div_le_denjoyDistortionConst hF hper hderiv t
  have hres := Convex.norm_image_sub_le_of_norm_deriv_le hf hbd convex_univ (mem_univ y)
    (mem_univ x)
  simpa only [Real.norm_eq_abs] using hres

/-- Chain rule for the $k$-th iterate of a $C^2$ real map $F : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_iterate_of_contDiff_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (k : ℕ) (x : ℝ) :
    HasDerivAt (F^[k]) (∏ j ∈ Finset.range k, deriv F (F^[j] x)) x := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  induction k with
  | zero => simp [hasDerivAt_id]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm, Function.iterate_succ']
    exact ((hdiff (F^[k] x)).hasDerivAt).comp x ih

private lemma deriv_iterate_eq_prod {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (k : ℕ) (x : ℝ) :
    deriv (F^[k]) x = ∏ j ∈ Finset.range k, deriv F (F^[j] x) :=
  (hasDerivAt_iterate_of_contDiff_two hF k x).deriv

/-- Strict positivity of $(F^k)'(x)$ for a $C^2$ map $F$ with $F' > 0$ everywhere. -/
theorem deriv_iterate_pos_of_contDiff_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (k : ℕ) (x : ℝ) :
    0 < deriv (F^[k]) x := by
  rw [deriv_iterate_eq_prod hF k x]
  exact Finset.prod_pos fun j _ ↦ hderiv _

private lemma log_deriv_iterate_eq_sum {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (k : ℕ) (x : ℝ) :
    Real.log (deriv (F^[k]) x) = ∑ j ∈ Finset.range k, Real.log (deriv F (F^[j] x)) := by
  rw [deriv_iterate_eq_prod hF k x]
  exact Real.log_prod fun j _ ↦ (hderiv _).ne'

/-- **Denjoy's bounded distortion inequality**: for a $C^2$ circle diffeomorphism lift
$F : \mathbb{R} \to \mathbb{R}$ ($F(x+1) = F(x)+1$, $F'(x) > 0$), if the lengths of the first $N$
iterates $F^k([a, b])$ satisfy $\sum_{k=0}^{N-1} (F^k(b) - F^k(a)) \le C$, then for all
$x, y \in [a, b]$, $(F^N)'(x) / (F^N)'(y) \le \exp(M(F) \cdot C)$. -/
theorem denjoy_distortion_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x)
    {a b : ℝ} (N : ℕ) {C : ℝ}
    (hsum : ∑ k ∈ Finset.range N, (F^[k] b - F^[k] a) ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    deriv (F^[N]) x / deriv (F^[N]) y ≤ Real.exp (denjoyDistortionConst F * C) := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hdx : 0 < deriv (F^[N]) x := deriv_iterate_pos_of_contDiff_two hF hderiv N x
  have hdy : 0 < deriv (F^[N]) y := deriv_iterate_pos_of_contDiff_two hF hderiv N y
  have hlog_div : Real.log (deriv (F^[N]) x / deriv (F^[N]) y) ≤ denjoyDistortionConst F * C := by
    rw [Real.log_div hdx.ne' hdy.ne', log_deriv_iterate_eq_sum hF hderiv N x,
      log_deriv_iterate_eq_sum hF hderiv N y, ← Finset.sum_sub_distrib]
    calc
      ∑ k ∈ Finset.range N, (Real.log (deriv F (F^[k] x)) - Real.log (deriv F (F^[k] y)))
          ≤ ∑ k ∈ Finset.range N, |Real.log (deriv F (F^[k] x)) - Real.log (deriv F (F^[k] y))| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ ∑ k ∈ Finset.range N, denjoyDistortionConst F * |F^[k] x - F^[k] y| :=
            Finset.sum_le_sum fun k _ ↦ abs_log_deriv_sub_le hF hper hderiv _ _
      _ ≤ ∑ k ∈ Finset.range N, denjoyDistortionConst F * (F^[k] b - F^[k] a) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
              (denjoyDistortionConst_nonneg F)
            have hmon := hsm.monotone.iterate k
            have hxa : F^[k] a ≤ F^[k] x := hmon hx.1
            have hxb : F^[k] x ≤ F^[k] b := hmon hx.2
            have hya : F^[k] a ≤ F^[k] y := hmon hy.1
            have hyb : F^[k] y ≤ F^[k] b := hmon hy.2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = denjoyDistortionConst F * ∑ k ∈ Finset.range N, (F^[k] b - F^[k] a) := by
            rw [← Finset.mul_sum]
      _ ≤ denjoyDistortionConst F * C :=
            mul_le_mul_of_nonneg_left hsum (denjoyDistortionConst_nonneg F)
  have hexp := Real.exp_le_exp.mpr hlog_div
  rwa [Real.exp_log (div_pos hdx hdy)] at hexp

private lemma surjective_of_continuous_add_one {F : ℝ → ℝ} (hFc : Continuous F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : Surjective F := by
  have hint : ∀ x : ℝ, ∀ k : ℤ, F (x + k) = F x + k := fun x k ↦ by
    simpa only [mul_one] using AddCircle.lift_add_int_mul hper x k
  intro y
  let m : ℤ := ⌈y - F 0⌉
  let n : ℤ := ⌊y - F 0⌋
  have h1 : F (n : ℝ) ≤ y := by
    have := hint 0 n; rw [zero_add] at this; linarith [Int.floor_le (y - F 0)]
  have h2 : y ≤ F (m : ℝ) := by
    have := hint 0 m; rw [zero_add] at this; linarith [Int.le_ceil (y - F 0)]
  have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Int.floor_le_ceil (y - F 0))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hFc.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

private lemma continuous_inv_of_strictMono {F G : ℝ → ℝ} (hFc : Continuous F) (hsm : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hFG : RightInverse G F) : Continuous G := by
  have hsurj : Surjective F := surjective_of_continuous_add_one hFc hper
  let e : ℝ ≃ₜ ℝ := (hsm.orderIsoOfSurjective F hsurj).toHomeomorph
  have heq : G = e.symm := funext fun y ↦ hsm.injective ((hFG y).trans (e.apply_symm_apply y).symm)
  exact heq ▸ e.symm.continuous

private lemma hasDerivAt_inv_iterate {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x)
    (hFG : RightInverse G F) (k : ℕ) (y : ℝ) :
    HasDerivAt (G^[k]) (deriv (F^[k]) (G^[k] y))⁻¹ y := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hGc : Continuous G := continuous_inv_of_strictMono hF.continuous hsm hper hFG
  have hF_d : HasDerivAt (F^[k]) (deriv (F^[k]) (G^[k] y)) (G^[k] y) := by
    rw [deriv_iterate_eq_prod hF k (G^[k] y)]
    exact hasDerivAt_iterate_of_contDiff_two hF k (G^[k] y)
  have hF_ne : deriv (F^[k]) (G^[k] y) ≠ 0 :=
    (deriv_iterate_pos_of_contDiff_two hF hderiv k (G^[k] y)).ne'
  have hFGk : ∀ z : ℝ, F^[k] (G^[k] z) = z := hFG.iterate k
  exact HasDerivAt.of_local_left_inverse (hGc.iterate k).continuousAt hF_d hF_ne
    (Eventually.of_forall hFGk)

/-- Inverse form of Denjoy's bounded distortion inequality: for the inverse lift $G = F^{-1}$ of a
$C^2$ circle diffeomorphism lift $F$, if $\sum_{k=0}^{N-1} (G^{k+1}(b) - G^{k+1}(a)) \le C$, then
for all $x, y \in [a, b]$, $(G^N)'(x) / (G^N)'(y) \le \exp(M(F) \cdot C)$. -/
theorem denjoy_distortion_bound_inv {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x)
    (hFG : RightInverse G F) {a b : ℝ} (N : ℕ) {C : ℝ}
    (hsum : ∑ k ∈ Finset.range N, (G^[k + 1] b - G^[k + 1] a) ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    deriv (G^[N]) x / deriv (G^[N]) y ≤ Real.exp (denjoyDistortionConst F * C) := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hGsm : StrictMono G := fun u v huv ↦ by
    by_contra hle
    exact huv.not_ge (by simpa only [hFG u, hFG v] using hsm.monotone (not_lt.mp hle))
  have hGN_x : G^[N] x ∈ Set.Icc (G^[N] a) (G^[N] b) :=
    ⟨(hGsm.monotone.iterate N) hx.1, (hGsm.monotone.iterate N) hx.2⟩
  have hGN_y : G^[N] y ∈ Set.Icc (G^[N] a) (G^[N] b) :=
    ⟨(hGsm.monotone.iterate N) hy.1, (hGsm.monotone.iterate N) hy.2⟩
  have hFG_sub : ∀ k : ℕ, k < N → ∀ z : ℝ, F^[k] (G^[N] z) = G^[N - k] z := fun k hk z ↦ by
    have hsplit : G^[N] z = G^[k] (G^[N - k] z) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk.le]
    rw [hsplit, hFG.iterate k]
  have hsum_F : ∑ k ∈ Finset.range N, (F^[k] (G^[N] b) - F^[k] (G^[N] a)) ≤ C := by
    have heq1 : ∑ k ∈ Finset.range N, (F^[k] (G^[N] b) - F^[k] (G^[N] a)) =
        ∑ k ∈ Finset.range N, (G^[N - k] b - G^[N - k] a) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkN := Finset.mem_range.mp hk
        rw [hFG_sub k hkN b, hFG_sub k hkN a]
    rw [heq1, ← Finset.sum_range_reflect (fun k ↦ G^[N - k] b - G^[N - k] a) N]
    have heq2 : ∑ j ∈ Finset.range N, (G^[N - (N - 1 - j)] b - G^[N - (N - 1 - j)] a) =
        ∑ j ∈ Finset.range N, (G^[j + 1] b - G^[j + 1] a) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjN := Finset.mem_range.mp hj
        have hidx : N - (N - 1 - j) = j + 1 := by omega
        rw [hidx]
    rwa [heq2]
  have hdx : deriv (G^[N]) x = (deriv (F^[N]) (G^[N] x))⁻¹ :=
    (hasDerivAt_inv_iterate hF hper hderiv hFG N x).deriv
  have hdy : deriv (G^[N]) y = (deriv (F^[N]) (G^[N] y))⁻¹ :=
    (hasDerivAt_inv_iterate hF hper hderiv hFG N y).deriv
  rw [hdx, hdy, inv_div_inv]
  exact denjoy_distortion_bound hF hper hderiv N hsum_F hGN_y hGN_x

end BoundedDistortion

/-! ### Part 3: Closest-return disjointness and Denjoy's $C^2$ theorem -/

section DenjoyTheorem

private lemma coe_intCast_eq_zero_local (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩

private lemma haarAddCircle_eq_volume_unitAddCircle :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  symm
  simpa only [ENNReal.ofReal_one, one_smul] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

/-- Normalized Haar measure of an open arc `circleIoo a b` with $b - a \le 1$. -/
theorem haarAddCircle_circleIoo {a b : ℝ} (hba : b - a ≤ 1) :
    AddCircle.haarAddCircle (circleIoo a b) = ENNReal.ofReal (b - a) := by
  rw [haarAddCircle_eq_volume_unitAddCircle,
    AddCircle.add_projection_respects_measure (1 : ℝ) a (isOpen_circleIoo a b).measurableSet]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' circleIoo a b ∩ Ioc a (a + 1) = Ioo a b := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_circleIoo_iff, mem_Ioc, mem_Ioo]
    refine ⟨fun ⟨⟨y, hy, hyx⟩, hx1, hx2⟩ ↦ ?_, fun ⟨hax, hxb⟩ ↦
      ⟨⟨x, ⟨hax, hxb⟩, rfl⟩, hax, hxb.le.trans (by linarith)⟩⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y x).mp hyx
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hy.1, hx2] : (-1 : ℝ) < k)
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith [hy.2, hx1] : (k : ℝ) < 1)
    obtain rfl : k = 0 := by omega
    rw [Int.cast_zero] at hk
    have hy_eq : y = x := sub_eq_zero.mp hk
    rwa [← hy_eq]
  rw [hpre, Real.volume_Ioo]

/-- The lengths of any finite pairwise-disjoint family of open circle arcs `circleIoo (u i) (v i)`
(with $0 \le v_i - u_i \le 1$) sum to at most $1$. -/
theorem sum_length_le_one_of_pairwiseDisjoint_circleIoo {ι : Type*} [Fintype ι]
    {u v : ι → ℝ} (huv : ∀ i, u i ≤ v i) (h1 : ∀ i, v i - u i ≤ 1)
    (hdisj : Pairwise (Disjoint on fun i ↦ circleIoo (u i) (v i))) :
    ∑ i : ι, (v i - u i) ≤ 1 := by
  have hmeas : ∀ i : ι, MeasurableSet (circleIoo (u i) (v i)) :=
    fun i ↦ (isOpen_circleIoo (u i) (v i)).measurableSet
  have hsum_meas : ∑ i : ι, AddCircle.haarAddCircle (circleIoo (u i) (v i)) ≤
      AddCircle.haarAddCircle (Set.univ : Set UnitAddCircle) := by
    rw [← tsum_fintype (L := SummationFilter.unconditional ι), ← measure_iUnion hdisj hmeas]
    exact measure_mono (subset_univ _)
  have huniv : AddCircle.haarAddCircle (Set.univ : Set UnitAddCircle) = 1 := measure_univ
  have heq : ∑ i : ι, AddCircle.haarAddCircle (circleIoo (u i) (v i)) =
      ∑ i : ι, ENNReal.ofReal (v i - u i) :=
    Finset.sum_congr rfl fun i _ ↦ haarAddCircle_circleIoo (h1 i)
  rw [heq, huniv, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (huv i)] at hsum_meas
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hsum_meas
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (huv i)),
    ENNReal.toReal_one] at htr

private lemma mem_Ico_circleIoo_abs_sub_lt_one {H : CircleDeg1Lift} {F : ℝ → ℝ} {α : ℝ}
    (hsem : ∀ x : ℝ, H (F x) = α + H x) {x y : ℝ} (hdist : |H y - H x| < 1) (j : ℕ) :
    |F^[j] y - F^[j] x| < 1 := by
  have hH_iter : ∀ z : ℝ, H (F^[j] z) = (j : ℝ) * α + H z := fun z ↦ by
    induction j with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', hsem, ih, Nat.cast_add, Nat.cast_one]; ring
  have hHdiff : |H (F^[j] y) - H (F^[j] x)| < 1 := by
    rw [hH_iter y, hH_iter x]; simpa only [add_sub_add_left_eq_sub] using hdist
  rw [abs_lt] at hHdiff ⊢
  constructor <;> by_contra! hle
  · have h1 : H (F^[j] y) + 1 ≤ H (F^[j] x) := by
      have hm := H.monotone (by linarith : F^[j] y + 1 ≤ F^[j] x)
      rwa [H.map_add_one] at hm
    linarith
  · have h1 : H (F^[j] x) + 1 ≤ H (F^[j] y) := by
      have hm := H.monotone (by linarith : F^[j] x + 1 ≤ F^[j] y)
      rwa [H.map_add_one] at hm
    linarith

private lemma pairwiseDisjoint_semiconj_arcs {H : CircleDeg1Lift} {F : ℝ → ℝ} {α : ℝ}
    (hα : Irrational α) (hsem : ∀ x : ℝ, H (F x) = α + H x) (k : ℕ) {x y : ℝ}
    (hxy : |H y - H x| = cfApproxDist α k) :
    Pairwise (Disjoint on fun j : Fin (convDen α k) ↦
      circleIoo (min (F^[j] x) (F^[j] y)) (max (F^[j] x) (F^[j] y))) := by
  have hlt_disj : ∀ j₁ j₂ : Fin (convDen α k), (j₁ : ℕ) < j₂ →
      Disjoint (circleIoo (min (F^[j₁] x) (F^[j₁] y)) (max (F^[j₁] x) (F^[j₁] y)))
        (circleIoo (min (F^[j₂] x) (F^[j₂] y)) (max (F^[j₂] x) (F^[j₂] y))) := by
    intro j₁ j₂ hlt
    rw [Set.disjoint_iff]
    rintro w ⟨hw₁, hw₂⟩
    have hH_iter : ∀ n : ℕ, ∀ z : ℝ, H (F^[n] z) = (n : ℝ) * α + H z := fun n z ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [iterate_succ_apply', hsem, ih, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨u₁, hu₁, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hw₁
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := (mem_circleIoo_iff _ _ _).mp hw₂
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u₂ u₁).mp hu₂_eq
    have hm_eq : u₂ = u₁ + m := by linarith
    have hmin_add : ∀ c a b : ℝ, min (c + a) (c + b) = c + min a b := fun c a b ↦ by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]
    have hmax_add : ∀ c a b : ℝ, max (c + a) (c + b) = c + max a b := fun c a b ↦ by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]
    have hH_u₁ : H u₁ ∈ Set.Icc ((j₁ : ℝ) * α + min (H x) (H y))
        ((j₁ : ℝ) * α + max (H x) (H y)) := by
      rw [← hmin_add, ← hmax_add, ← hH_iter j₁ x, ← hH_iter j₁ y]
      rcases le_total (F^[j₁] x) (F^[j₁] y) with h | h
      · rw [min_eq_left h, max_eq_right h] at hu₁
        rw [min_eq_left (H.monotone h), max_eq_right (H.monotone h)]
        exact ⟨H.monotone hu₁.1.le, H.monotone hu₁.2.le⟩
      · rw [min_eq_right h, max_eq_left h] at hu₁
        rw [min_eq_right (H.monotone h), max_eq_left (H.monotone h)]
        exact ⟨H.monotone hu₁.1.le, H.monotone hu₁.2.le⟩
    have hH_u₂ : H u₁ + m ∈ Set.Icc ((j₂ : ℝ) * α + min (H x) (H y))
        ((j₂ : ℝ) * α + max (H x) (H y)) := by
      rw [← H.map_add_int u₁ m, ← hm_eq, ← hmin_add, ← hmax_add, ← hH_iter j₂ x, ← hH_iter j₂ y]
      rcases le_total (F^[j₂] x) (F^[j₂] y) with h | h
      · rw [min_eq_left h, max_eq_right h] at hu₂
        rw [min_eq_left (H.monotone h), max_eq_right (H.monotone h)]
        exact ⟨H.monotone hu₂.1.le, H.monotone hu₂.2.le⟩
      · rw [min_eq_right h, max_eq_left h] at hu₂
        rw [min_eq_right (H.monotone h), max_eq_left (H.monotone h)]
        exact ⟨H.monotone hu₂.1.le, H.monotone hu₂.2.le⟩
    have hspan : max (H x) (H y) - min (H x) (H y) = cfApproxDist α k := by
      rw [max_sub_min_eq_abs]; simpa [abs_sub_comm] using hxy
    let d : ℕ := (j₂ : ℕ) - (j₁ : ℕ)
    have hd_cast : (d : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by exact_mod_cast Nat.cast_sub hlt.le
    have hd_ge : 1 ≤ d := by omega
    have hd_lt_k : d < convDen α k := by have := j₂.isLt; omega
    have hd_lt : d < convDen α (k + 1) := hd_lt_k.trans_le (convDen_le_succ hα k)
    have habs_le : |(d : ℝ) * α - (m : ℝ)| ≤ cfApproxDist α k := by
      rw [hd_cast, abs_le]; exact ⟨by linarith [hH_u₁.1, hH_u₂.2], by linarith [hH_u₁.2, hH_u₂.1]⟩
    have hne_eq : |(d : ℝ) * α - (m : ℝ)| ≠ cfApproxDist α k := fun heq ↦ by
      rw [cfApproxDist_def, abs_eq_abs] at heq
      rcases heq with hpos | hneg
      · have hne0 : (convDen α k : ℤ) - (d : ℤ) ≠ 0 := by omega
        have hrat : α * (((convDen α k : ℤ) - (d : ℤ) : ℤ) : ℝ) =
            (((convNum α k : ℤ) - m : ℤ) : ℝ) := by push_cast; linarith
        exact (irrational_iff_ne_rational α).mp hα _ _ hne0
          (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hne0) hrat)
      · have hne0 : (convDen α k : ℤ) + (d : ℤ) ≠ 0 := by omega
        have hrat : α * (((convDen α k : ℤ) + (d : ℤ) : ℤ) : ℝ) =
            (((convNum α k : ℤ) + m : ℤ) : ℝ) := by push_cast; linarith
        exact (irrational_iff_ne_rational α).mp hα _ _ hne0
          (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hne0) hrat)
    have hlt_dist : Real.distInt ((d : ℝ) * α) < cfApproxDist α k :=
      (Real.distInt_le_abs_sub_int ((d : ℝ) * α) m).trans_lt (lt_of_le_of_ne habs_le hne_eq)
    exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k hd_ge hd_lt)
  intro j₁ j₂ hne
  rcases lt_trichotomy (j₁ : ℕ) j₂ with hlt | heq | hgt
  · exact hlt_disj j₁ j₂ hlt
  · exact absurd (Fin.ext heq) hne
  · exact (hlt_disj j₂ j₁ hgt).symm

private lemma poincare_abs_sub_eq_cfApproxDist_of_pow_add {F G : ℝ → ℝ}
    (hsm : StrictMono F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hFG : RightInverse G F)
    (k : ℕ) (y : ℝ) :
    let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
    let α := F_lift.translationNumber
    let H := F_lift.poincareSemiconjLift
    Irrational α →
      |H y - H (G^[convDen α k] y + (convNum α k : ℝ))| = cfApproxDist α k := by
  intro F_lift α H hα
  have hsem : ∀ x : ℝ, H (F x) = α + H x := F_lift.poincareSemiconjLift_apply_map
  have hsem_G : ∀ z : ℝ, H (G z) = H z - α := fun z ↦ by
    have := hsem (G z); rw [hFG z] at this; linarith
  have hsem_Gn : ∀ n : ℕ, ∀ z : ℝ, H (G^[n] z) = H z - (n : ℝ) * α := fun n z ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [iterate_succ_apply', hsem_G, ih, Nat.cast_add, Nat.cast_one]; ring
  rw [H.map_add_int, hsem_Gn (convDen α k) y]
  have heq : H y - (H y - (convDen α k : ℝ) * α + (convNum α k : ℝ)) =
      (convDen α k : ℝ) * α - (convNum α k : ℝ) := by ring
  rw [heq, cfApproxDist_def]

/-- **Closest-return disjointness for irrational-rotation semiconjugacies**: for a continuous
strictly increasing degree-one lift $F : \mathbb{R} \to \mathbb{R}$ with right-inverse $G = F^{-1}$
and irrational translation number $\alpha$, setting $x = G^{q_k}(y) + p_k$, the $q_k$ open arcs
between $F^j(x)$ and $F^j(y)$ ($0 \le j < q_k$) are pairwise disjoint modulo $1$ and their lengths
sum to at most $1$. -/
theorem pairwiseDisjoint_convergent_arcs {F G : ℝ → ℝ} (hsm : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hFG : RightInverse G F)
    (hα : Irrational (⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩ :
      CircleDeg1Lift).translationNumber)
    (y : ℝ) (k : ℕ) :
    let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
    let α := F_lift.translationNumber
    let x := G^[convDen α k] y + (convNum α k : ℝ)
    Pairwise (Disjoint on fun j : Fin (convDen α k) ↦
      circleIoo (min (F^[j] x) (F^[j] y)) (max (F^[j] x) (F^[j] y))) ∧
      ∑ j ∈ Finset.range (convDen α k), |F^[j] y - F^[j] x| ≤ 1 := by
  intro F_lift α x
  let H := F_lift.poincareSemiconjLift
  have hxy : |H y - H x| = cfApproxDist α k :=
    poincare_abs_sub_eq_cfApproxDist_of_pow_add hsm hper hFG k y hα
  have hdisj :=
    pairwiseDisjoint_semiconj_arcs hα F_lift.poincareSemiconjLift_apply_map k hxy
  have hD_lt : cfApproxDist α k < 1 :=
    (cfApproxDist_lt_one_div_convDen hα k).trans_le (div_le_self zero_le_one
      (by exact_mod_cast one_le_convDen hα (k + 1)))
  have hlen_lt : ∀ j : Fin (convDen α k), |F^[j] y - F^[j] x| < 1 := fun j ↦
    mem_Ico_circleIoo_abs_sub_lt_one F_lift.poincareSemiconjLift_apply_map (hxy ▸ hD_lt) j
  have hsum_fin : ∑ j : Fin (convDen α k),
      (max (F^[j] x) (F^[j] y) - min (F^[j] x) (F^[j] y)) ≤ 1 :=
    sum_length_le_one_of_pairwiseDisjoint_circleIoo
      (u := fun j : Fin (convDen α k) ↦ min (F^[j] x) (F^[j] y))
      (v := fun j : Fin (convDen α k) ↦ max (F^[j] x) (F^[j] y))
      (fun _ ↦ min_le_max)
      (fun j ↦ by rw [max_sub_min_eq_abs]; simpa [abs_sub_comm] using (hlen_lt j).le)
      hdisj
  have hsum_eq : ∑ j ∈ Finset.range (convDen α k), |F^[j] y - F^[j] x| =
      ∑ j : Fin (convDen α k), (max (F^[j] x) (F^[j] y) - min (F^[j] x) (F^[j] y)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [max_sub_min_eq_abs, abs_sub_comm]
  exact ⟨hdisj, hsum_eq ▸ hsum_fin⟩

/-- **Denjoy's closest-return derivative product bound**: for a $C^2$ circle diffeomorphism lift
$F$ with right-inverse $G$ and irrational translation number $\alpha$, every $t \in \mathbb{R}$ and
$k \in \mathbb{N}$ satisfy $(F^{q_k})'(t) \cdot (G^{q_k})'(t) \ge \exp(-M(F))$. -/
theorem mul_deriv_iterate_convDen_ge {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x)
    (hFG : RightInverse G F)
    (hα : Irrational (⟨⟨F, (strictMono_of_deriv_pos hderiv).monotone⟩,
      fun x ↦ by simpa using hper x⟩ : CircleDeg1Lift).translationNumber)
    (t : ℝ) (k : ℕ) :
    let α := (⟨⟨F, (strictMono_of_deriv_pos hderiv).monotone⟩,
      fun x ↦ by simpa using hper x⟩ : CircleDeg1Lift).translationNumber
    Real.exp (-denjoyDistortionConst F) ≤
      deriv (F^[convDen α k]) t * deriv (G^[convDen α k]) t := by
  intro α
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  let q : ℕ := convDen α k
  let p : ℤ := convNum α k
  let x : ℝ := G^[q] t + (p : ℝ)
  have hsum_len := (pairwiseDisjoint_convergent_arcs hsm hper hFG hα t k).2
  have hsum_box : ∑ j ∈ Finset.range q, (F^[j] (max x t) - F^[j] (min x t)) ≤ 1 := by
    have heq : ∀ j : ℕ, F^[j] (max x t) - F^[j] (min x t) = |F^[j] t - F^[j] x| := fun j ↦ by
      rcases le_total x t with h | h
      · rw [max_eq_right h, min_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr ((hsm.monotone.iterate j) h))]
      · rw [max_eq_left h, min_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr ((hsm.monotone.iterate j) h))]
        ring
    simpa only [Finset.sum_congr rfl fun j _ ↦ heq j] using hsum_len
  have hbd := denjoy_distortion_bound hF hper hderiv q hsum_box
    (x := x) (y := t) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [mul_one] at hbd
  have hF_add_int : ∀ n : ℕ, ∀ z : ℝ, ∀ m : ℤ, F^[n] (z + m) = F^[n] z + m := fun n z m ↦ by
    induction n with
    | zero => simp
    | succ r ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simpa only [mul_one] using AddCircle.lift_add_int_mul hper (F^[r] z) m
  have hper_q : Periodic (deriv (F^[q])) (p : ℝ) := fun z ↦ by
    have hfun : (fun u : ℝ ↦ F^[q] (u + p)) = fun u : ℝ ↦ F^[q] u + p :=
      funext fun u ↦ hF_add_int q u p
    have hd1 : HasDerivAt (F^[q]) (deriv (F^[q]) (z + p)) (z + p) := by
      rw [deriv_iterate_eq_prod hF q (z + p)]
      exact hasDerivAt_iterate_of_contDiff_two hF q (z + p)
    have hd2 : HasDerivAt (fun u : ℝ ↦ F^[q] (u + p)) (deriv (F^[q]) (z + p)) z := by
      have hc := hd1.comp z ((hasDerivAt_id z).add_const (p : ℝ))
      rwa [mul_one] at hc
    have hd3 : HasDerivAt (fun u : ℝ ↦ F^[q] u + p) (deriv (F^[q]) z) z := by
      rw [deriv_iterate_eq_prod hF q z]
      exact (hasDerivAt_iterate_of_contDiff_two hF q z).add_const (p : ℝ)
    rw [hfun] at hd2
    exact hd2.unique hd3
  have hderiv_x : deriv (F^[q]) x = deriv (F^[q]) (G^[q] t) := by
    simpa only [x] using hper_q (G^[q] t)
  have hderiv_G : deriv (G^[q]) t = (deriv (F^[q]) (G^[q] t))⁻¹ :=
    (hasDerivAt_inv_iterate hF hper hderiv hFG q t).deriv
  have hpos_x : 0 < deriv (F^[q]) x := deriv_iterate_pos_of_contDiff_two hF hderiv q x
  have hpos_t : 0 < deriv (F^[q]) t := deriv_iterate_pos_of_contDiff_two hF hderiv q t
  rw [hderiv_G, ← hderiv_x, ← div_eq_mul_inv, Real.exp_neg]
  exact inv_le_of_inv_le₀ (div_pos hpos_t hpos_x) (by simpa only [inv_div] using hbd)

private lemma isOrientPres_of_circleDeg1Lift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hsm : StrictMono F) (hFc : Continuous F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hsem : ∀ x : ℝ, (F x : UnitAddCircle) = f (x : UnitAddCircle)) :
    IsOrientationPreservingCircleHomeo f := by
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
  have hbij : Bijective F_lift := ⟨hsm.injective, surjective_of_continuous_add_one hFc hper⟩
  have heq : F_lift.toCircle = f := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]
    exact hsem x
  rw [← heq]
  exact F_lift.isOrientationPreservingCircleHomeo_toCircle hbij

private lemma irrational_translationNumber_of_circleRotationNumber {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : Continuous F) (hsm : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hsem : ∀ x : ℝ, (F x : UnitAddCircle) = f (x : UnitAddCircle))
    (hα : Irrational (circleRotationNumber f)) :
    let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
    Irrational F_lift.translationNumber ∧ periodicPts f = ∅ ∧
      circleRotation F_lift.translationNumber = circleRotation (circleRotationNumber f) := by
  intro F_lift
  have hbij : Bijective F_lift := ⟨hsm.injective, surjective_of_continuous_add_one hF hper⟩
  have heq : F_lift.toCircle = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]; exact hsem x
  have hrot : circleRotationNumber f = Int.fract F_lift.translationNumber := by
    rw [← heq]
    exact F_lift.circleRotationNumber_toCircle hbij
  have hτ : Irrational F_lift.translationNumber := by
    rw [hrot, Int.fract] at hα
    simpa only [sub_add_cancel] using hα.add_intCast ⌊F_lift.translationNumber⌋
  have hper_empty : periodicPts f = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hne : (periodicPts F_lift.toCircle).Nonempty := ⟨z, by rwa [heq]⟩
    obtain ⟨m, n, hn, hrat⟩ :=
      (F_lift.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber hF).mp hne
    exact (irrational_iff_ne_rational F_lift.translationNumber).mp hτ m n
      (by exact_mod_cast hn.ne') (by simpa using hrat)
  have hrot_eq : circleRotation F_lift.translationNumber =
      circleRotation (circleRotationNumber f) := by
    rw [← heq]
    exact (F_lift.circleRotation_circleRotationNumber_toCircle hbij).symm
  exact ⟨hτ, hper_empty, hrot_eq⟩

private lemma zpow_lift_props {F_homeo : ℝ ≃ₜ ℝ} {φ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsm : StrictMono F_homeo) (hper : ∀ x : ℝ, F_homeo (x + 1) = F_homeo x + 1)
    (hsem : ∀ x : ℝ, (F_homeo x : UnitAddCircle) = φ (x : UnitAddCircle)) (n : ℤ) :
    (∀ u : ℝ, ((F_homeo ^ n) u : UnitAddCircle) = (φ ^ n) (u : UnitAddCircle)) ∧
      StrictMono (F_homeo ^ n) ∧
      ∀ z : ℝ, (F_homeo ^ n) (z + 1) = (F_homeo ^ n) z + 1 := by
  have hp : ∀ m : ℕ,
      (∀ u : ℝ, ((F_homeo ^ (m : ℤ)) u : UnitAddCircle) = (φ ^ (m : ℤ)) (u : UnitAddCircle)) ∧
        StrictMono (F_homeo ^ (m : ℤ)) ∧
        ∀ z : ℝ, (F_homeo ^ (m : ℤ)) (z + 1) = (F_homeo ^ (m : ℤ)) z + 1 := fun m ↦ by
    induction m with
    | zero => exact ⟨fun _ ↦ by simp, fun _ _ h ↦ h, fun _ ↦ by simp⟩
    | succ r ih =>
      refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_, fun z ↦ ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, add_comm (r : ℤ) 1, zpow_one_add, zpow_one_add,
          Homeomorph.mul_apply, Homeomorph.mul_apply, ← ih.1 u, hsem]
      · rw [Nat.cast_add, Nat.cast_one, add_comm (r : ℤ) 1, zpow_one_add, Homeomorph.mul_apply,
          Homeomorph.mul_apply]
        exact hsm (ih.2.1 huv)
      · rw [Nat.cast_add, Nat.cast_one, add_comm (r : ℤ) 1, zpow_one_add, Homeomorph.mul_apply,
          Homeomorph.mul_apply, ih.2.2 z, hper]
  cases n with
  | ofNat m => exact hp m
  | negSucc m =>
    have hpos := hp (m + 1)
    have hsum0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
    have hneg_F : F_homeo ^ ((m + 1 : ℕ) : ℤ) * F_homeo ^ Int.negSucc m = 1 := by
      rw [← zpow_add, hsum0, zpow_zero]
    have hneg_φ : φ ^ ((m + 1 : ℕ) : ℤ) * φ ^ Int.negSucc m = 1 := by
      rw [← zpow_add, hsum0, zpow_zero]
    have hcan_F : ∀ z : ℝ, (F_homeo ^ ((m + 1 : ℕ) : ℤ)) ((F_homeo ^ Int.negSucc m) z) = z :=
      fun z ↦ congrArg (fun e : ℝ ≃ₜ ℝ ↦ e z) hneg_F
    have hcan_φ : ∀ w : UnitAddCircle,
        (φ ^ ((m + 1 : ℕ) : ℤ)) ((φ ^ Int.negSucc m) w) = w :=
      fun w ↦ congrArg (fun e : UnitAddCircle ≃ₜ UnitAddCircle ↦ e w) hneg_φ
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_, fun z ↦ ?_⟩
    · apply (φ ^ ((m + 1 : ℕ) : ℤ)).injective
      rw [← hpos.1 ((F_homeo ^ Int.negSucc m) u), hcan_F u, hcan_φ]
    · by_contra hle
      have h1 := hpos.2.1.monotone (not_lt.mp hle)
      rw [hcan_F v, hcan_F u] at h1
      exact huv.not_ge h1
    · apply hpos.2.1.injective
      rw [hcan_F (z + 1), hpos.2.2 ((F_homeo ^ Int.negSucc m) z), hcan_F z]

private lemma wandering_arc_pairwiseDisjoint {F_homeo : ℝ ≃ₜ ℝ}
    {φ : UnitAddCircle ≃ₜ UnitAddCircle} {Ω : Set UnitAddCircle} {a b : ℝ}
    (hsm : StrictMono F_homeo) (hper : ∀ x : ℝ, F_homeo (x + 1) = F_homeo x + 1)
    (hsem : ∀ x : ℝ, (F_homeo x : UnitAddCircle) = φ (x : UnitAddCircle))
    (hper_empty : periodicPts φ = ∅) (hΩ_inv : ∀ n : ℤ, (φ ^ n) '' Ω = Ω)
    (ha_Ω : (a : UnitAddCircle) ∈ Ω)
    (hIoo_sub : Ioo a b ⊆ (((↑) : ℝ → UnitAddCircle) ⁻¹' Ω)ᶜ) :
    (∀ n : ℤ, (F_homeo ^ n) b - (F_homeo ^ n) a ≤ 1) ∧
      Pairwise (Disjoint on fun n : ℤ ↦ circleIoo ((F_homeo ^ n) a) ((F_homeo ^ n) b)) := by
  have hzpow := fun n : ℤ ↦ zpow_lift_props hsm hper hsem n
  have hF_pow_coe : ∀ n : ℤ, ∀ u : ℝ, ((F_homeo ^ n) u : UnitAddCircle) =
      (φ ^ n) (u : UnitAddCircle) := fun n ↦ (hzpow n).1
  have hF_pow_sm : ∀ n : ℤ, StrictMono (F_homeo ^ n) := fun n ↦ (hzpow n).2.1
  have hF_add_one : ∀ n : ℤ, ∀ z : ℝ, (F_homeo ^ n) (z + 1) = (F_homeo ^ n) z + 1 :=
    fun n ↦ (hzpow n).2.2
  have hlen_le_one : ∀ n : ℤ, (F_homeo ^ n) b - (F_homeo ^ n) a ≤ 1 := fun n ↦ by
    by_contra! hgt
    have ha1_mem : ((a + 1 : ℝ) : UnitAddCircle) ∈ Ω := by
      rwa [AddCircle.coe_add_period]
    have hlt_a1 : a + 1 < b := (hF_pow_sm n).lt_iff_lt.mp (by rw [hF_add_one]; linarith)
    exact hIoo_sub ⟨by linarith, hlt_a1⟩ ha1_mem
  refine ⟨hlen_le_one, fun n₁ n₂ hne ↦ ?_⟩
  rw [Function.onFun, Set.disjoint_iff]
  rintro z ⟨hz₁, hz₂⟩
  obtain ⟨u₁, hu₁, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hz₁
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := (mem_circleIoo_iff _ _ _).mp hz₂
  set d : ℤ := n₁ - n₂ with hd_def
  have h_img_Ioo : ∀ m : ℤ, ∀ v ∈ Ioo ((F_homeo ^ m) a) ((F_homeo ^ m) b),
      (v : UnitAddCircle) ∈ (φ ^ m) '' circleIoo a b := fun m v hv ↦ by
    let w : ℝ := (F_homeo ^ (-m)) v
    have hvw : (F_homeo ^ m) w = v := by
      have hm : F_homeo ^ m * F_homeo ^ (-m) = 1 := by rw [← zpow_add]; simp
      exact congrArg (fun e : ℝ ≃ₜ ℝ ↦ e v) hm
    refine ⟨(w : UnitAddCircle), ⟨w, ⟨(hF_pow_sm m).lt_iff_lt.mp (hvw.symm ▸ hv.1),
      (hF_pow_sm m).lt_iff_lt.mp (hvw.symm ▸ hv.2)⟩, rfl⟩, by rw [← hF_pow_coe m w, hvw]⟩
  have hmem1 : (u₁ : UnitAddCircle) ∈ (φ ^ n₁) '' circleIoo a b := h_img_Ioo n₁ u₁ hu₁
  have hmem2 : (u₁ : UnitAddCircle) ∈ (φ ^ n₂) '' circleIoo a b :=
    hu₂_eq ▸ h_img_Ioo n₂ u₂ hu₂
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := hmem1
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := hmem2
  have hw₂_inv : (φ ^ (-n₂)) (u₁ : UnitAddCircle) = w₂ := by
    rw [← hw₂_eq]; change (φ ^ (-n₂) * φ ^ n₂) w₂ = w₂; rw [← zpow_add]; simp
  have hd_eq : (φ ^ d) w₁ = w₂ := by
    rw [← hw₂_inv, ← hw₁_eq]; change (φ ^ d) w₁ = (φ ^ (-n₂) * φ ^ n₁) w₁
    rw [← zpow_add, add_comm, ← sub_eq_add_neg]
  obtain ⟨t₀', ht₀', rfl⟩ := (mem_circleIoo_iff _ _ _).mp hw₁
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hw₂
  obtain ⟨m_int, hm_int⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
    ((F_homeo ^ d) t₀') y₀).mp (by rw [hF_pow_coe d t₀', hd_eq])
  let c₀ : ℝ := (F_homeo ^ d) a - m_int
  let d₀ : ℝ := (F_homeo ^ d) b - m_int
  have hy_mem : y₀ ∈ Ioo c₀ d₀ :=
    ⟨by linarith [(hF_pow_sm d) ht₀'.1], by linarith [(hF_pow_sm d) ht₀'.2]⟩
  have hc₀_mem : (c₀ : UnitAddCircle) ∈ Ω := by
    have hc₀_coe : (c₀ : UnitAddCircle) = (((F_homeo ^ d) a : ℝ) : UnitAddCircle) := by
      change (((F_homeo ^ d) a - m_int : ℝ) : UnitAddCircle) = _
      rw [AddCircle.coe_sub, coe_intCast_eq_zero_local, sub_zero]
    rw [hc₀_coe, hF_pow_coe d a, ← hΩ_inv d]
    exact ⟨(a : UnitAddCircle), ha_Ω, rfl⟩
  have hIoo_c₀d₀ : Ioo c₀ d₀ ⊆ (((↑) : ℝ → UnitAddCircle) ⁻¹' Ω)ᶜ := fun s hs hsS ↦ by
    let r : ℝ := (F_homeo ^ (-d)) (s + m_int)
    have hdr : (F_homeo ^ d) r = s + m_int := by
      have hm : F_homeo ^ d * F_homeo ^ (-d) = 1 := by rw [← zpow_add]; simp
      exact congrArg (fun e : ℝ ≃ₜ ℝ ↦ e (s + m_int)) hm
    have hra : a < r := (hF_pow_sm d).lt_iff_lt.mp (by linarith [hs.1])
    have hrb : r < b := (hF_pow_sm d).lt_iff_lt.mp (by linarith [hs.2])
    have hr_mem : (r : UnitAddCircle) ∈ Ω := by
      have hcoe : ((F_homeo ^ d) r : UnitAddCircle) = (s : UnitAddCircle) := by
        rw [hdr, AddCircle.coe_add, coe_intCast_eq_zero_local, add_zero]
      have hs_mem : ((F_homeo ^ d) r : UnitAddCircle) ∈ Ω := hcoe.symm ▸ hsS
      rw [hF_pow_coe d r] at hs_mem
      have hback := mem_image_of_mem (φ ^ (-d)) hs_mem
      have hcan : (φ ^ (-d)) ((φ ^ d) (r : UnitAddCircle)) = (r : UnitAddCircle) := by
        change (φ ^ (-d) * φ ^ d) (r : UnitAddCircle) = (r : UnitAddCircle)
        rw [← zpow_add]; simp
      rwa [hcan, hΩ_inv (-d)] at hback
    exact hIoo_sub ⟨hra, hrb⟩ hr_mem
  have hc₀_le_a : c₀ ≤ a := by
    by_contra! hac₀
    exact hIoo_sub ⟨hac₀, hy_mem.1.trans hy₀.2⟩ hc₀_mem
  have ha_le_c₀ : a ≤ c₀ := by
    by_contra! hc₀a
    exact hIoo_c₀d₀ ⟨hc₀a, hy₀.1.trans hy_mem.2⟩ ha_Ω
  have hper_a : (φ ^ d) (a : UnitAddCircle) = (a : UnitAddCircle) := by
    rw [← hF_pow_coe d a,
      show (F_homeo ^ d) a = a + m_int by linarith [le_antisymm ha_le_c₀ hc₀_le_a],
      AddCircle.coe_add, coe_intCast_eq_zero_local, add_zero]
  have hiter_zpow : ∀ m : ℕ, (⇑φ)^[m] = ⇑(φ ^ (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => ext q; simp
    | succ k ih =>
      ext q; rw [iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1,
        zpow_one_add, Homeomorph.mul_apply]
  obtain ⟨m, hdm | hdm⟩ := Int.eq_nat_or_neg d
  · have hm_pos : 0 < m := by
      have hd_ne : d ≠ 0 := hd_def ▸ sub_ne_zero.mpr hne
      omega
    have hp : IsPeriodicPt φ m (a : UnitAddCircle) := by
      rw [IsPeriodicPt, IsFixedPt, hiter_zpow m, ← hdm]
      exact hper_a
    have ha_in : (a : UnitAddCircle) ∈ periodicPts φ := ⟨m, hm_pos, hp⟩
    rwa [hper_empty] at ha_in
  · have hm_pos : 0 < m := by
      have hd_ne : d ≠ 0 := hd_def ▸ sub_ne_zero.mpr hne
      omega
    have hpos_a : (φ ^ (m : ℤ)) (a : UnitAddCircle) = (a : UnitAddCircle) := by
      have hneg_a : (φ ^ (-(m : ℤ))) (a : UnitAddCircle) = (a : UnitAddCircle) := hdm ▸ hper_a
      calc
        (φ ^ (m : ℤ)) (a : UnitAddCircle) =
            (φ ^ (m : ℤ)) ((φ ^ (-(m : ℤ))) (a : UnitAddCircle)) := by rw [hneg_a]
        _ = (φ ^ ((m : ℤ) + -(m : ℤ))) (a : UnitAddCircle) := by
          rw [zpow_add, Homeomorph.mul_apply]
        _ = (a : UnitAddCircle) := by simp
    have hp : IsPeriodicPt φ m (a : UnitAddCircle) := by
      rw [IsPeriodicPt, IsFixedPt, hiter_zpow m]
      exact hpos_a
    have ha_in : (a : UnitAddCircle) ∈ periodicPts φ := ⟨m, hm_pos, hp⟩
    rwa [hper_empty] at ha_in

/-- **Denjoy's theorem (lift form)**: for a $C^2$ orientation-preserving degree-one circle lift $F$
inducing $f : \mathbb{S} \to \mathbb{S}$ with irrational rotation number, the canonical Poincaré
semiconjugacy lift `F_lift.poincareSemiconjLift` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_poincareSemiconjLift_of_contDiff_two {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 2 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (hα : Irrational (circleRotationNumber f)) :
    StrictMono ⇑(⟨⟨F, (strictMono_of_deriv_pos hderiv).monotone⟩,
      fun x ↦ by simpa using hFL.map_add_one x⟩ : CircleDeg1Lift).poincareSemiconjLift := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hper := hFL.map_add_one
  have hsem : ∀ x : ℝ, (F x : UnitAddCircle) = f (x : UnitAddCircle) :=
    fun x ↦ hFL.toIsCircleMapLift.semiconj x
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
  have hbij : Bijective F_lift :=
    ⟨hsm.injective, surjective_of_continuous_add_one hF.continuous hper⟩
  have heq : F_lift.toCircle = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]; exact hsem x
  obtain ⟨hτ, hper_empty, _⟩ :=
    irrational_translationNumber_of_circleRotationNumber hF.continuous hsm hper hsem hα
  have hper_F : periodicPts F_lift.toCircle = ∅ := by rwa [heq]
  have hH_cont : Continuous ⇑F_lift.poincareSemiconjLift :=
    F_lift.continuous_poincareSemiconjLift_of_irrational hτ
  let φ : UnitAddCircle ≃ₜ UnitAddCircle := F_lift.toHomeomorphOfBijective hbij
  have hφ_eq : ⇑φ = f := by rw [F_lift.coe_toHomeomorphOfBijective, heq]
  by_contra hnot
  have hnot_univ : discreteOmegaLimit F_lift.toCircle 0 ≠ Set.univ := fun huniv ↦
    hnot (F_lift.poincareSemiconjLift.strictMono_of_discreteOmegaLimit_eq_univ hH_cont
      F_lift.semiconj_toCircle_poincareSemiconjLift hτ huniv)
  set Ω : Set UnitAddCircle := discreteOmegaLimit F_lift.toCircle 0
  have hΩ_closed : IsClosed Ω := isClosed_discreteOmegaLimit F_lift.toCircle 0
  have hΩ_ne : Ω.Nonempty := by
    have himg := F_lift.image_discreteOmegaLimit_poincareSemiconjLift hF.continuous hper_F 0
    obtain ⟨w, hw, _⟩ := himg.symm.subset (mem_univ (0 : UnitAddCircle))
    exact ⟨w, hw⟩
  have hΩ_inv : ∀ n : ℤ, (φ ^ n) '' Ω = Ω := fun n ↦ by
    have hconj_n : (φ ^ n).IsTopologicalConjugacy F_lift.toCircle F_lift.toCircle := fun z ↦ by
      change (φ ^ n) (φ z) = φ ((φ ^ n) z)
      have hcomm : φ ^ n * φ = φ * φ ^ n := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
      exact congrArg (fun g : UnitAddCircle ≃ₜ UnitAddCircle ↦ g z) hcomm
    have heq_base := F_lift.discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty hF.continuous
      hper_F ((φ ^ n) 0) 0
    rw [hconj_n.image_discreteOmegaLimit 0]
    exact heq_base
  obtain ⟨z₀, hz₀⟩ := nonempty_compl.mpr hnot_univ
  induction z₀ using QuotientAddGroup.induction_on with | H t₀ =>
  let S_pre : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' Ω
  have hS_closed : IsClosed S_pre := hΩ_closed.preimage (AddCircle.continuous_mk' 1)
  have hS_per : ∀ x : ℝ, ∀ k : ℤ, x + k ∈ S_pre ↔ x ∈ S_pre := fun x k ↦ by
    change ((x + k : ℝ) : UnitAddCircle) ∈ Ω ↔ (x : UnitAddCircle) ∈ Ω
    rw [AddCircle.coe_add, coe_intCast_eq_zero_local, add_zero]
  obtain ⟨w₁, hw₁⟩ := hΩ_ne
  induction w₁ using QuotientAddGroup.induction_on with | H r₁ =>
  have hr₁_lo : r₁ + (⌊t₀ - r₁⌋ : ℤ) ∈ S_pre ∩ Iic t₀ :=
    ⟨(hS_per r₁ _).mpr hw₁, mem_Iic.mpr (by linarith [Int.floor_le (t₀ - r₁)])⟩
  have hr₁_hi : r₁ + (⌈t₀ - r₁⌉ : ℤ) ∈ S_pre ∩ Ici t₀ :=
    ⟨(hS_per r₁ _).mpr hw₁, mem_Ici.mpr (by linarith [Int.le_ceil (t₀ - r₁)])⟩
  let a : ℝ := sSup (S_pre ∩ Iic t₀)
  let b : ℝ := sInf (S_pre ∩ Ici t₀)
  have ha_mem : a ∈ S_pre ∩ Iic t₀ :=
    (hS_closed.inter isClosed_Iic).csSup_mem ⟨_, hr₁_lo⟩ ⟨t₀, fun _ h ↦ h.2⟩
  have hb_mem : b ∈ S_pre ∩ Ici t₀ :=
    (hS_closed.inter isClosed_Ici).csInf_mem ⟨_, hr₁_hi⟩ ⟨t₀, fun _ h ↦ h.2⟩
  have hab : a < b :=
    (lt_of_le_of_ne ha_mem.2 fun h ↦ hz₀ (h ▸ ha_mem.1)).trans
      (lt_of_le_of_ne hb_mem.2 fun h ↦ hz₀ (h.symm ▸ hb_mem.1))
  have hIoo_sub : Ioo a b ⊆ S_preᶜ := fun u hu huS ↦ by
    rcases le_or_gt u t₀ with h | h
    · exact hu.1.not_ge (le_csSup ⟨t₀, fun _ hx ↦ hx.2⟩ ⟨huS, h⟩)
    · exact hu.2.not_ge (csInf_le ⟨t₀, fun _ hx ↦ hx.2⟩ ⟨huS, h.le⟩)
  let F_homeo : ℝ ≃ₜ ℝ := (hsm.orderIsoOfSurjective F hbij.2).toHomeomorph
  let G : ℝ → ℝ := ⇑F_homeo.symm
  have hFG : RightInverse G F := fun y ↦ F_homeo.apply_symm_apply y
  have hsem_φ : ∀ x : ℝ, (F_homeo x : UnitAddCircle) = φ (x : UnitAddCircle) := fun x ↦ by
    change (F x : UnitAddCircle) = φ (x : UnitAddCircle)
    rw [hsem x, hφ_eq]
  have hF_pow_sm : ∀ n : ℤ, StrictMono (F_homeo ^ n) :=
    fun n ↦ (zpow_lift_props hsm hper hsem_φ n).2.1
  obtain ⟨hlen_le_one, hdisj_int⟩ := wandering_arc_pairwiseDisjoint hsm hper
    hsem_φ (by rwa [hφ_eq]) hΩ_inv ha_mem.1 hIoo_sub
  let M : ℝ := denjoyDistortionConst F
  let c : ℝ := 2 * Real.exp (-M / 2) * (b - a)
  have hc_pos : 0 < c := by positivity
  have hlower : ∀ k : ℕ,
      c ≤ ((F_homeo ^ (convDen F_lift.translationNumber (2 * k) : ℤ)) b -
          (F_homeo ^ (convDen F_lift.translationNumber (2 * k) : ℤ)) a) +
        ((F_homeo ^ (-(convDen F_lift.translationNumber (2 * k) : ℤ))) b -
          (F_homeo ^ (-(convDen F_lift.translationNumber (2 * k) : ℤ))) a) := fun k ↦ by
    let q : ℕ := convDen F_lift.translationNumber (2 * k)
    have hhom_iter : ∀ e : ℝ ≃ₜ ℝ, ∀ m : ℕ, ⇑(e ^ (m : ℤ)) = (⇑e)^[m] := fun e m ↦ by
      induction m with
      | zero => ext z; simp
      | succ r ih =>
        ext z; rw [Nat.cast_add, Nat.cast_one, add_comm (r : ℤ) 1, zpow_one_add,
          Homeomorph.mul_apply, iterate_succ_apply', ih]
    have hF_pow : ⇑(F_homeo ^ (q : ℤ)) = F^[q] := hhom_iter F_homeo q
    have hG_pow : ⇑(F_homeo ^ (-(q : ℤ))) = G^[q] := by
      have hinv : F_homeo ^ (-(q : ℤ)) = (F_homeo⁻¹) ^ (q : ℤ) := by rw [zpow_neg, ← inv_zpow]
      rw [hinv, hhom_iter F_homeo⁻¹ q]
      rfl
    rw [hF_pow, hG_pow]
    let ψ : ℝ → ℝ := fun t ↦ F^[q] t + G^[q] t
    have hψ_d : ∀ t : ℝ, HasDerivAt ψ (deriv (F^[q]) t + deriv (G^[q]) t) t := fun t ↦ by
      have hdF : HasDerivAt (F^[q]) (deriv (F^[q]) t) t := by
        rw [deriv_iterate_eq_prod hF q t]
        exact hasDerivAt_iterate_of_contDiff_two hF q t
      have hdG : HasDerivAt (G^[q]) (deriv (G^[q]) t) t := by
        have h := hasDerivAt_inv_iterate hF hper hderiv hFG q t
        rwa [← h.deriv] at h
      exact hdF.add hdG
    have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_d t).differentiableAt
    have hψ_deriv : ∀ t : ℝ, 2 * Real.exp (-M / 2) ≤ deriv ψ t := fun t ↦ by
      rw [(hψ_d t).deriv]
      have hdt_F : 0 ≤ deriv (F^[q]) t := (deriv_iterate_pos_of_contDiff_two hF hderiv q t).le
      have hdt_G : 0 ≤ deriv (G^[q]) t := by
        rw [(hasDerivAt_inv_iterate hF hper hderiv hFG q t).deriv]
        exact inv_nonneg.mpr (deriv_iterate_pos_of_contDiff_two hF hderiv q (G^[q] t)).le
      have hprod := mul_deriv_iterate_convDen_ge hF hper hderiv hFG hτ t (2 * k)
      have hsqrt_le : Real.exp (-M / 2) ≤ Real.sqrt (deriv (F^[q]) t * deriv (G^[q]) t) := by
        rw [show (-M / 2 : ℝ) = (-M) / 2 by ring, Real.exp_half]
        exact Real.sqrt_le_sqrt hprod
      have hsq : 0 ≤ (Real.sqrt (deriv (F^[q]) t) - Real.sqrt (deriv (G^[q]) t)) ^ 2 :=
        sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hdt_F, Real.sq_sqrt hdt_G, mul_assoc 2, ← Real.sqrt_mul hdt_F] at hsq
      linarith
    have hmvt := mul_sub_le_image_sub_of_le_deriv hψ_diff hψ_deriv hab.le
    dsimp only [ψ] at hmvt
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  have hN_mul : 1 < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
  let idx : Fin N ⊕ Fin N → ℤ := fun s ↦ match s with
    | Sum.inl i => (convDen F_lift.translationNumber (2 * i.val) : ℤ)
    | Sum.inr i => -(convDen F_lift.translationNumber (2 * i.val) : ℤ)
  have hidx_inj : Injective idx := by
    have hstrict : StrictMono (fun n : ℕ ↦ convDen F_lift.translationNumber (2 * n)) :=
      strictMono_nat_of_lt_succ fun n ↦ convDen_lt_add_two hτ (2 * n)
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Fin.ext (hstrict.injective (by
        have := congrArg Int.toNat h; simpa [idx] using this)))
    · have hi : (0 : ℤ) < convDen F_lift.translationNumber (2 * i.val) := by
        exact_mod_cast one_le_convDen hτ (2 * i.val)
      have hj : (0 : ℤ) < convDen F_lift.translationNumber (2 * j.val) := by
        exact_mod_cast one_le_convDen hτ (2 * j.val)
      dsimp [idx] at h; omega
    · have hi : (0 : ℤ) < convDen F_lift.translationNumber (2 * i.val) := by
        exact_mod_cast one_le_convDen hτ (2 * i.val)
      have hj : (0 : ℤ) < convDen F_lift.translationNumber (2 * j.val) := by
        exact_mod_cast one_le_convDen hτ (2 * j.val)
      dsimp [idx] at h; omega
    · exact congrArg Sum.inr (Fin.ext (hstrict.injective (by
        have hpos : (convDen F_lift.translationNumber (2 * i.val) : ℤ) =
            (convDen F_lift.translationNumber (2 * j.val) : ℤ) := by dsimp [idx] at h; omega
        exact_mod_cast hpos)))
  have hdisj_fin : Pairwise (Disjoint on fun s : Fin N ⊕ Fin N ↦
      circleIoo ((F_homeo ^ idx s) a) ((F_homeo ^ idx s) b)) :=
    fun _ _ hs ↦ hdisj_int (hidx_inj.ne hs)
  have hsum_le_1 := sum_length_le_one_of_pairwiseDisjoint_circleIoo
    (fun s ↦ (hF_pow_sm (idx s)).monotone hab.le) (fun s ↦ hlen_le_one (idx s)) hdisj_fin
  have hsum_ge : (N : ℝ) * c ≤ ∑ s : Fin N ⊕ Fin N,
      ((F_homeo ^ idx s) b - (F_homeo ^ idx s) a) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    calc
      (N : ℝ) * c = ∑ _i : Fin N, c := by simp
      _ ≤ ∑ i : Fin N, (((F_homeo ^ idx (Sum.inl i)) b - (F_homeo ^ idx (Sum.inl i)) a) +
          ((F_homeo ^ idx (Sum.inr i)) b - (F_homeo ^ idx (Sum.inr i)) a)) :=
        Finset.sum_le_sum fun i _ ↦ hlower i.val
  linarith

/-- **Denjoy's $C^2$ conjugacy theorem**: every orientation-preserving $C^2$ circle
diffeomorphism $f : \mathbb{S} \to \mathbb{S}$ (lifted by $F : \mathbb{R} \to \mathbb{R}$ with
$F(x + 1) = F(x) + 1$ and $F'(x) > 0$) with irrational rotation number $\alpha$ is topologically
conjugate to `circleRotation α` via a basepoint-preserving orientation-preserving circle
homeomorphism $h$ ($h(0) = 0$). -/
theorem denjoy_conjugate_circleRotation_of_contDiff_two {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 2 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (hα : Irrational (circleRotationNumber f)) :
    ∃ h : UnitAddCircle ≃ₜ UnitAddCircle,
      HasDegPosOneLift h ∧ h 0 = 0 ∧ Semiconj h f (circleRotation (circleRotationNumber f)) := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hper := hFL.map_add_one
  have hsem : ∀ x : ℝ, (F x : UnitAddCircle) = f (x : UnitAddCircle) :=
    fun x ↦ hFL.toIsCircleMapLift.semiconj x
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
  have hbij : Bijective F_lift :=
    ⟨hsm.injective, surjective_of_continuous_add_one hF.continuous hper⟩
  have heq : F_lift.toCircle = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]; exact hsem x
  obtain ⟨hτ, _, hrot_eq⟩ :=
    irrational_translationNumber_of_circleRotationNumber hF.continuous hsm hper hsem hα
  let H := F_lift.poincareSemiconjLift
  have hH_sm : StrictMono ⇑H := strictMono_poincareSemiconjLift_of_contDiff_two hF hFL hderiv hα
  have hH_cont : Continuous ⇑H := F_lift.continuous_poincareSemiconjLift_of_irrational hτ
  have hH_bij : Bijective ⇑H := ⟨hH_sm.injective, H.continuous_iff_surjective.mp hH_cont⟩
  let h₁ : UnitAddCircle ≃ₜ UnitAddCircle := H.toHomeomorphOfBijective hH_bij
  have hsem₁ : Semiconj h₁ f (circleRotation (circleRotationNumber f)) := by
    rw [← hrot_eq]; nth_rw 1 [← heq]
    exact F_lift.semiconj_toCircle_poincareSemiconjLift
  have h₁_deg : HasDegPosOneLift h₁ :=
    (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo h₁).mpr
      (H.isOrientationPreservingCircleHomeo_toCircle hH_bij)
  let h : UnitAddCircle ≃ₜ UnitAddCircle := h₁.trans (Homeomorph.addLeft (-h₁ 0))
  have h_deg : HasDegPosOneLift h :=
    hasDegPosOneLift_trans h₁_deg
      ((hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr
        (isOrientationPreservingCircleHomeo_addLeft (-h₁ 0)))
  have h_zero : h 0 = 0 := by simp [h]
  have h_sem : Semiconj h f (circleRotation (circleRotationNumber f)) := fun z ↦ by
    simp only [h, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
    rw [hsem₁.eq z, circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft, add_left_comm]
  exact ⟨h, h_deg, h_zero, h_sem⟩

end DenjoyTheorem

end Dynamics
