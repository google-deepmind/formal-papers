module

public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.Lift

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Topological Conjugacy, Ruelle Identity, and Unique Measure of Maximal Entropy for Expanding Maps

Canonical topological semiconjugacy and homeomorphic conjugacy from any $C^r$ ($1 \le r$)
expanding circle map $f : \mathbb{S} \to \mathbb{S}$ of degree $K = \mathrm{expandingDeg}(f) \ge 2$
to the linear multiplication endomorphism `circleMulMap K`, discrete preimage fibers via
`expandingBranch`, the canonical measure of maximal entropy `expandingCircleMME f` with its
Ruelle preimage-sum integral identity, the $K$-adic Markov partition `mulMarkovPartition K`,
and the Kolmogorov--Sinai entropy calculation and uniqueness of the measure of maximal entropy.

## Main declarations

- `Dynamics.expandingConjugacyLift`, `Dynamics.expandingConjugacyHomeo`: uniform-limit conjugacy
  lift on $\mathbb{R}$ and quotient circle homeomorphism conjugating $f$ to `circleMulMap K`.
- `Dynamics.preimage_singleton_eq_image_expandingBranch`,
  `Dynamics.sum_preimage_singleton_eq`: exact $K$-branch fiber decomposition and finite sums.
- `Dynamics.expandingCircleMME`, `Dynamics.measurePreserving_expandingCircleMME`,
  `Dynamics.ergodic_expandingCircleMME`, `Dynamics.integral_sum_preimage_expandingCircleMME`:
  canonical MME, invariance, ergodicity, and Ruelle integral identity.
- `Dynamics.mulMarkovPartition`, `Dynamics.kolmogorovSinaiEntropy_circleMulMap_volume`,
  `Dynamics.eq_volume_of_kolmogorovSinaiEntropy_circleMulMap_eq`,
  `Dynamics.kolmogorovSinaiEntropy_expandingCircleMME`,
  `Dynamics.eq_expandingCircleMME_of_kolmogorovSinaiEntropy_eq`,
  `Dynamics.isUniqueMME_expandingCircleMME`: $K$-adic generating partition, exact entropy
  $\log K$, and uniqueness of the measure of maximal entropy.
- `Dynamics.expandingCircleMME_circleMulMap`,
  `Dynamics.kolmogorovSinaiEntropy_sinCosExpandingMap_MME`,
  `Dynamics.dirac_zero_ne_expandingCircleMME`: linear, real-analytic, and non-MME witnesses.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

section TopologicalConjugacy

private noncomputable def conjApprox (f : UnitAddCircle → UnitAddCircle) (n : ℕ) (x : ℝ) : ℝ :=
  ((expandingDeg f : ℝ) ^ n)⁻¹ * (circleMapLift f)^[n] x

private lemma conjApprox_continuous {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) : Continuous (conjApprox f n) :=
  continuous_const.mul ((isCircleMapLift_circleMapLift hf.continuous).continuous_lift.iterate n)

private lemma exists_bound_lift_sub_deg_mul {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    ∃ C ≥ 0, ∀ y : ℝ, |circleMapLift f y - (expandingDeg f : ℝ) * y| ≤ C := by
  let K := expandingDeg f
  let g : ℝ → ℝ := fun y ↦ |circleMapLift f y - (K : ℝ) * y|
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hper : Periodic g 1 := fun y ↦ by
    have hdeg : circleMapLift f (y + 1) = circleMapLift f y + (K : ℝ) := by
      rw [hF.map_add_one_eq_add_degree, ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]; norm_cast
    dsimp only [g]; rw [hdeg]; congr 1; ring
  have hg_cont : Continuous g := (hF.continuous_lift.sub (continuous_const.mul continuous_id)).abs
  obtain ⟨y₀, -, hy₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, zero_le_one⟩ :
    (Icc (0 : ℝ) 1).Nonempty) hg_cont.continuousOn
  refine ⟨g y₀, abs_nonneg _, fun y ↦ ?_⟩
  have hgy : g y = g (Int.fract y) := by
    conv_lhs => rw [← Int.fract_add_floor y]
    simpa [smul_eq_mul] using hper.int_mul ⌊y⌋ (Int.fract y)
  change g y ≤ g y₀
  rw [hgy]
  exact hy₀ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

private lemma conjApprox_succ_sub_le {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    ∃ C ≥ 0, ∀ n (x : ℝ), |conjApprox f (n + 1) x - conjApprox f n x| ≤
      ((expandingDeg f : ℝ)⁻¹) ^ (n + 1) * C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_lift_sub_deg_mul hf
  refine ⟨C, hC0, fun n x ↦ ?_⟩
  have hK_pos : (0 : ℝ) < expandingDeg f :=
    by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hf.two_le_expandingDeg)
  have hdiff : conjApprox f (n + 1) x - conjApprox f n x =
      ((expandingDeg f : ℝ)⁻¹) ^ (n + 1) *
        (circleMapLift f ((circleMapLift f)^[n] x) -
          (expandingDeg f : ℝ) * (circleMapLift f)^[n] x) := by
    simp only [conjApprox, Function.iterate_succ_apply', pow_succ', inv_pow]
    field_simp [hK_pos.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hK_pos.le) _)]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (inv_nonneg.mpr hK_pos.le) _)

private lemma uniform_cauchy_conjApprox {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ, |conjApprox f n x - conjApprox f m x| < ε := by
  obtain ⟨C, hC0, hstep⟩ := conjApprox_succ_sub_le hf
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv_lt : (expandingDeg f : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsum : Summable (fun k : ℕ ↦ ((expandingDeg f : ℝ)⁻¹) ^ (k + 1) * C) :=
    ((summable_geometric_of_lt_one (by positivity) hinv_lt).comp_injective
      Nat.succ_injective).mul_right C
  have htail : ∀ {m n : ℕ}, m ≤ n → ∀ x : ℝ, |conjApprox f n x - conjApprox f m x| ≤
      ∑ k ∈ Finset.Ico m n, ((expandingDeg f : ℝ)⁻¹) ^ (k + 1) * C := by
    intro m n hmn x
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn]
      have htri := abs_add_le (conjApprox f (n + 1) x - conjApprox f n x)
        (conjApprox f n x - conjApprox f m x)
      rw [sub_add_sub_cancel] at htri
      linarith [hstep n x]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq
    (ε / 2) (half_pos hε)
  have hbound : ∀ {m n : ℕ}, m ≤ n → m ≥ N → n ≥ N → ∀ x : ℝ,
      |conjApprox f n x - conjApprox f m x| < ε := fun {m n} hmn hm hn x ↦ by
    have hd := hN n hn m hm
    rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico
      (fun k : ℕ ↦ ((expandingDeg f : ℝ)⁻¹) ^ (k + 1) * C) hmn, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hd
    exact (htail hmn x).trans_lt (hd.trans (half_lt_self hε))
  refine ⟨N, fun m hm n hn x ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hbound hmn hm hn x
  · rw [abs_sub_comm]; exact hbound hnm hn hm x

/-- Canonical real conjugacy lift $H_f(x) = \lim_{n \to \infty} K^{-n} \tilde{f}^n(x)$ for a
$C^r$ ($r \ge 1$) expanding circle map $f$ of expanding degree $K = \mathrm{expandingDeg}(f)$, and
$0$ if $f$ is not expanding. -/
noncomputable def expandingConjugacyLift (f : UnitAddCircle → UnitAddCircle) (x : ℝ) : ℝ :=
  @dite _ (IsExpandingCircleMap 1 f) (Classical.propDecidable _)
    (fun _ ↦ limUnder atTop (fun n : ℕ ↦ ((expandingDeg f : ℝ) ^ n)⁻¹ * (circleMapLift f)^[n] x))
    (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.expandingConjugacyLift`. -/
lemma expandingConjugacyLift_def (f : UnitAddCircle → UnitAddCircle) (x : ℝ) :
    expandingConjugacyLift f x =
      @dite _ (IsExpandingCircleMap 1 f) (Classical.propDecidable _)
        (fun _ ↦ limUnder atTop
          (fun n : ℕ ↦ ((expandingDeg f : ℝ) ^ n)⁻¹ * (circleMapLift f)^[n] x))
        (fun _ ↦ 0) := by rfl

/-- On any non-expanding circle map, `expandingConjugacyLift f` vanishes identically. -/
theorem expandingConjugacyLift_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 1 f) : expandingConjugacyLift f = 0 := by
  ext x; rw [expandingConjugacyLift_def, dite_eq_right_of_eq_false (eq_false hf)]; rfl

private lemma tendsto_conjApprox_at {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ conjApprox f n x) atTop (𝓝 (expandingConjugacyLift f x)) := by
  have hf1 : IsExpandingCircleMap 1 f := hf.mono_regularity le_rfl hf.one_le
  have hcauchy : CauchySeq (fun n : ℕ ↦ conjApprox f n x) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := uniform_cauchy_conjApprox hf ε hε
    ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN n hn m hm x⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [expandingConjugacyLift_def, dite_eq_left_of_eq_true (eq_true hf1)]
  exact hy.limUnder_eq ▸ hy

/-- Uniform convergence of $n \mapsto K^{-n} \tilde{f}^n(x)$ to `expandingConjugacyLift f`. -/
theorem tendstoUniformly_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    TendstoUniformly (fun n : ℕ ↦ fun x : ℝ ↦
      ((expandingDeg f : ℝ) ^ n)⁻¹ * (circleMapLift f)^[n] x)
      (expandingConjugacyLift f) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := uniform_cauchy_conjApprox hf (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with m hm x
  have hle : |conjApprox f m x - expandingConjugacyLift f x| ≤ ε / 2 := le_of_tendsto
    ((tendsto_const_nhds.sub (tendsto_conjApprox_at hf x)).abs)
    (eventually_ge_atTop N |>.mono fun n hn ↦ by rw [abs_sub_comm]; exact (hN m hm n hn x).le)
  rw [Real.dist_eq, abs_sub_comm]; exact hle.trans_lt (half_lt_self hε)

/-- Pointwise convergence of $n \mapsto K^{-n} \tilde{f}^n(x)$ to `expandingConjugacyLift f x`. -/
theorem tendsto_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((expandingDeg f : ℝ) ^ n)⁻¹ * (circleMapLift f)^[n] x) atTop
      (𝓝 (expandingConjugacyLift f x)) :=
  tendsto_conjApprox_at hf x

/-- Continuity of `expandingConjugacyLift f` for every circle map $f$. -/
theorem continuous_expandingConjugacyLift (f : UnitAddCircle → UnitAddCircle) :
    Continuous (expandingConjugacyLift f) := by
  by_cases hf : IsExpandingCircleMap 1 f
  · exact (tendstoUniformly_expandingConjugacyLift hf).continuous
      (Eventually.of_forall fun n ↦ conjApprox_continuous hf n).frequently
  · rw [expandingConjugacyLift_of_not_isExpandingCircleMap hf]; exact continuous_zero

/-- Degree-$1$ equivariance `expandingConjugacyLift f (x + 1) = expandingConjugacyLift f x + 1`. -/
theorem expandingConjugacyLift_add_one {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) :
    expandingConjugacyLift f (x + 1) = expandingConjugacyLift f x + 1 := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hK_pos : (0 : ℝ) < expandingDeg f :=
    by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hf.two_le_expandingDeg)
  have heq : ∀ n : ℕ, conjApprox f n (x + 1) = conjApprox f n x + 1 := fun n ↦ by
    have hdeg : (circleMapLift f)^[n] (x + 1) =
        (circleMapLift f)^[n] x + (expandingDeg f : ℝ) ^ n := by
      rw [(hF.iterate n).map_add_one_eq_add_degree, hF.circleLiftDegree_iterate n,
        ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]; push_cast; rfl
    simp only [conjApprox, hdeg, mul_add, inv_mul_cancel₀ (pow_ne_zero n hK_pos.ne')]
  have ht := (tendsto_conjApprox_at hf x).add_const 1
  simp_rw [← heq] at ht; exact tendsto_nhds_unique (tendsto_conjApprox_at hf (x + 1)) ht

/-- Integer translation equivariance
`expandingConjugacyLift f (x + k) = expandingConjugacyLift f x + k`. -/
theorem expandingConjugacyLift_add_int {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) (k : ℤ) :
    expandingConjugacyLift f (x + k) = expandingConjugacyLift f x + k := by
  simpa using AddCircle.lift_add_int_mul (T := 1) (expandingConjugacyLift_add_one hf) x k

/-- Semiconjugacy on $\mathbb{R}$ with the canonical lift:
`expandingConjugacyLift f (circleMapLift f x) = expandingDeg f * expandingConjugacyLift f x`. -/
theorem expandingConjugacyLift_comp {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) :
    expandingConjugacyLift f (circleMapLift f x) =
      (expandingDeg f : ℝ) * expandingConjugacyLift f x := by
  have hK_pos : (0 : ℝ) < expandingDeg f :=
    by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hf.two_le_expandingDeg)
  have heq : ∀ n : ℕ, conjApprox f n (circleMapLift f x) =
      (expandingDeg f : ℝ) * conjApprox f (n + 1) x := fun n ↦ by
    simp only [conjApprox, Function.iterate_succ_apply, pow_succ', mul_inv]; field_simp [hK_pos.ne']
  have ht : Tendsto (fun n : ℕ ↦ (expandingDeg f : ℝ) * conjApprox f (n + 1) x) atTop
      (𝓝 ((expandingDeg f : ℝ) * expandingConjugacyLift f x)) :=
    tendsto_const_nhds.mul ((tendsto_conjApprox_at hf x).comp (tendsto_add_atTop_nat 1))
  simp_rw [← heq] at ht
  exact tendsto_nhds_unique (tendsto_conjApprox_at hf (circleMapLift f x)) ht

/-- Iterated semiconjugacy on $\mathbb{R}$ with the canonical lift `circleMapLift f`. -/
theorem expandingConjugacyLift_iterate {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) (x : ℝ) :
    expandingConjugacyLift f ((circleMapLift f)^[n] x) =
      (expandingDeg f : ℝ) ^ n * expandingConjugacyLift f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', expandingConjugacyLift_comp hf, ih, pow_succ]; ring

/-- Semiconjugacy on $\mathbb{R}$ for an arbitrary continuous lift $G$ of $f$, up to the integer
shift separating $G$ from `circleMapLift f`. -/
theorem expandingConjugacyLift_comp_of_isCircleMapLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {G : ℝ → ℝ} (hG : IsCircleMapLift G f) :
    ∃ k : ℤ, ∀ x : ℝ, expandingConjugacyLift f (G x) =
      (expandingDeg f : ℝ) * expandingConjugacyLift f x + k := by
  obtain ⟨k, hk⟩ :=
    hG.exists_int_sub_eq_of_isCircleMapLift (isCircleMapLift_circleMapLift hf.continuous)
  exact ⟨k, fun x ↦ by rw [hk x, expandingConjugacyLift_add_int hf, expandingConjugacyLift_comp hf]⟩

private lemma monotone_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : Monotone (expandingConjugacyLift f) := fun x y hxy ↦
  le_of_tendsto_of_tendsto (tendsto_conjApprox_at hf x) (tendsto_conjApprox_at hf y)
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (((strictMono_of_one_lt_deriv hf.one_lt_deriv_circleMapLift).iterate n).monotone hxy)
      (by positivity))

/-- Strict monotonicity of `expandingConjugacyLift f` for every expanding circle map $f$. -/
theorem strictMono_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : StrictMono (expandingConjugacyLift f) := fun x y hxy ↦ by
  let F := circleMapLift f
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hlam : 1 < circleMinExpansion f := one_lt_circleMinExpansion hf
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const
    (sub_pos.mpr hxy)).eventually_ge_atTop 1).exists
  have hinv :=
    abs_expandingCircleLiftInv_iterate_sub_le_circleMinExpansion hf hF m (F^[m] y) (F^[m] x)
  have hbij : Bijective (F^[m]) :=
    (bijective_of_one_lt_deriv hf.one_lt_deriv_circleMapLift).iterate m
  have hleft : ∀ t : ℝ, expandingCircleLiftInv (F^[m]) (F^[m] t) = t := fun t ↦ by
    rw [expandingCircleLiftInv_def]; exact Function.leftInverse_invFun hbij.1 t
  rw [hleft y, hleft x, abs_of_pos (sub_pos.mpr hxy), abs_of_pos
    (sub_pos.mpr (((strictMono_of_one_lt_deriv hf.one_lt_deriv_circleMapLift).iterate m) hxy)),
    inv_pow] at hinv
  have hgap : (1 : ℝ) ≤ F^[m] y - F^[m] x := hm.trans
    ((le_inv_mul_iff₀ (pow_pos (zero_lt_one.trans hlam) m)).mp hinv)
  have hmono := monotone_expandingConjugacyLift hf (by linarith : F^[m] x + 1 ≤ F^[m] y)
  rw [expandingConjugacyLift_add_one hf, expandingConjugacyLift_iterate hf,
    expandingConjugacyLift_iterate hf] at hmono
  have hKm_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ m := by
    have : 2 ≤ expandingDeg f := hf.two_le_expandingDeg; positivity
  nlinarith

/-- Surjectivity of `expandingConjugacyLift f` on $\mathbb{R}$ for every expanding circle map
$f$. -/
theorem surjective_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : Surjective (expandingConjugacyLift f) := by
  have hmono := monotone_expandingConjugacyLift hf
  refine (continuous_expandingConjugacyLift f).surjective (tendsto_atTop_atTop.mpr fun b ↦
    ⟨⌈b - expandingConjugacyLift f 0⌉, fun x hx ↦ ?_⟩)
    (tendsto_atBot_atBot.mpr fun b ↦ ⟨⌊b - expandingConjugacyLift f 0⌋, fun x hx ↦ ?_⟩)
  · have := expandingConjugacyLift_add_int hf 0 ⌈b - expandingConjugacyLift f 0⌉
    rw [zero_add] at this; linarith [hmono hx, Int.le_ceil (b - expandingConjugacyLift f 0)]
  · have := expandingConjugacyLift_add_int hf 0 ⌊b - expandingConjugacyLift f 0⌋
    rw [zero_add] at this; linarith [hmono hx, Int.floor_le (b - expandingConjugacyLift f 0)]

/-- Bijectivity of `expandingConjugacyLift f` on $\mathbb{R}$ for every expanding circle map $f$. -/
theorem bijective_expandingConjugacyLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : Bijective (expandingConjugacyLift f) :=
  ⟨(strictMono_expandingConjugacyLift hf).injective, surjective_expandingConjugacyLift hf⟩

/-- Canonical quotient circle homeomorphism `UnitAddCircle ≃ₜ UnitAddCircle` induced by
`expandingConjugacyLift f`, conjugating any expanding circle map $f$ to
`circleMulMap (expandingDeg f)` (and equal to `Homeomorph.refl UnitAddCircle` when $f$ is not
expanding). -/
noncomputable def expandingConjugacyHomeo (f : UnitAddCircle → UnitAddCircle) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  @dite _ (IsExpandingCircleMap 1 f) (Classical.propDecidable _)
    (fun hf ↦ AddCircle.homeomorphOfLift
      (Function.Periodic.lift (f := fun x : ℝ ↦ (expandingConjugacyLift f x : UnitAddCircle))
        fun x ↦ (congrArg ((↑) : ℝ → UnitAddCircle) (expandingConjugacyLift_add_one hf x)).trans
          (AddCircle.coe_add_period 1 (expandingConjugacyLift f x)))
      one_ne_zero (strictMono_expandingConjugacyLift hf).injective
      (continuous_expandingConjugacyLift f) (expandingConjugacyLift_add_one hf)
      fun x ↦ Function.Periodic.lift_coe _ x)
    (fun _ ↦ Homeomorph.refl UnitAddCircle)

/-- Definitional equality for `Dynamics.expandingConjugacyHomeo`. -/
lemma expandingConjugacyHomeo_def (f : UnitAddCircle → UnitAddCircle) :
    expandingConjugacyHomeo f =
      @dite _ (IsExpandingCircleMap 1 f) (Classical.propDecidable _)
        (fun hf ↦ AddCircle.homeomorphOfLift
          (Function.Periodic.lift (f := fun x : ℝ ↦ (expandingConjugacyLift f x : UnitAddCircle))
            fun x ↦
              (congrArg ((↑) : ℝ → UnitAddCircle) (expandingConjugacyLift_add_one hf x)).trans
                (AddCircle.coe_add_period 1 (expandingConjugacyLift f x)))
          one_ne_zero (strictMono_expandingConjugacyLift hf).injective
          (continuous_expandingConjugacyLift f) (expandingConjugacyLift_add_one hf)
          fun x ↦ Function.Periodic.lift_coe _ x)
        (fun _ ↦ Homeomorph.refl UnitAddCircle) := by rfl

/-- On any non-expanding circle map, `expandingConjugacyHomeo f` is the identity homeomorphism. -/
theorem expandingConjugacyHomeo_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 1 f) :
    expandingConjugacyHomeo f = Homeomorph.refl UnitAddCircle := by
  rw [expandingConjugacyHomeo_def]; exact dite_eq_right_of_eq_false (eq_false hf)

/-- Evaluation of `Dynamics.expandingConjugacyHomeo f` on `(x : UnitAddCircle)` when $f$ is
expanding. -/
theorem expandingConjugacyHomeo_coe {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) :
    expandingConjugacyHomeo f (x : UnitAddCircle) =
      (expandingConjugacyLift f x : UnitAddCircle) := by
  have hf1 : IsExpandingCircleMap 1 f := hf.mono_regularity le_rfl hf.one_le
  rw [expandingConjugacyHomeo_def, dite_eq_left_of_eq_true (eq_true hf1),
    AddCircle.coe_homeomorphOfLift]
  exact Function.Periodic.lift_coe _ x

/-- Topological conjugacy equation
`expandingConjugacyHomeo f (f z) = circleMulMap (expandingDeg f) (expandingConjugacyHomeo f z)`. -/
theorem expandingConjugacyHomeo_semiconj {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (z : UnitAddCircle) :
    expandingConjugacyHomeo f (f z) =
      circleMulMap (expandingDeg f) (expandingConjugacyHomeo f z) := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  have hF := isCircleMapLift_circleMapLift hf.continuous
  rw [← hF.semiconj x, expandingConjugacyHomeo_coe hf, expandingConjugacyHomeo_coe hf,
    expandingConjugacyLift_comp hf, ← circleMulMap_coe]

/-- Function-level semiconjugacy for `expandingConjugacyHomeo f`. -/
theorem expandingConjugacyHomeo_semiconj_fun {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    Semiconj (expandingConjugacyHomeo f) f (circleMulMap (expandingDeg f)) :=
  expandingConjugacyHomeo_semiconj hf

/-- Inverse semiconjugacy
`Semiconj (expandingConjugacyHomeo f).symm (circleMulMap (expandingDeg f)) f`. -/
theorem expandingConjugacyHomeo_symm_semiconj {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    Semiconj (expandingConjugacyHomeo f).symm (circleMulMap (expandingDeg f)) f := fun z ↦ by
  apply (expandingConjugacyHomeo f).injective
  rw [(expandingConjugacyHomeo f).apply_symm_apply, expandingConjugacyHomeo_semiconj hf,
    (expandingConjugacyHomeo f).apply_symm_apply]

end TopologicalConjugacy

section PreimageFibers

/-- Exact $K^n$-branch decomposition of the iterated preimage fiber
`f^[n] ⁻¹' {(x : UnitAddCircle)}`. -/
theorem preimage_iterate_singleton_eq_image_expandingBranch {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ}
    (hF : IsCircleMapLift F f) (n : ℕ) (x : ℝ) :
    f^[n] ⁻¹' {(x : UnitAddCircle)} =
      ↑(Finset.image (fun j : Fin (expandingDeg f ^ n) ↦
        ((expandingBranch F n j.val x : ℝ) : UnitAddCircle)) Finset.univ) := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, Finset.coe_image, Finset.mem_coe,
    Finset.mem_univ, true_and, mem_image]
  refine ⟨fun hy ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ coe_iterate_expandingBranch hf hF n j.val x⟩
  have hderiv : ∀ t : ℝ, 1 < deriv F t := hf.one_lt_deriv_of_isCircleMapLift hF
  have hbij := (bijective_of_one_lt_deriv hderiv).iterate n
  let t₀ : ℝ := expandingCircleLiftInv (F^[n]) x
  have ht₀ : F^[n] t₀ = x := by
    dsimp only [t₀]; rw [expandingCircleLiftInv_def]; exact Function.rightInverse_invFun hbij.2 x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  let u₀ : ℝ := (AddCircle.equivIco (1 : ℝ) t₀ (u : UnitAddCircle) : ℝ)
  have hu₀_mem := (AddCircle.equivIco (1 : ℝ) t₀ (u : UnitAddCircle)).property
  have hu₀_eq : (u₀ : UnitAddCircle) = (u : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (F^[n] u₀) x).mp
    (by rw [(hF.iterate n).semiconj u₀, hu₀_eq, hy])
  have hFn_per : F^[n] (t₀ + 1) = x + ((expandingDeg f ^ n : ℕ) : ℝ) := by
    rw [(hF.iterate n).map_add_one_eq_add_degree, ht₀, hF.circleLiftDegree_iterate n,
      ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]; push_cast; rfl
  have hlo : x ≤ F^[n] u₀ :=
    ht₀ ▸ ((strictMono_of_one_lt_deriv hderiv).iterate n).monotone hu₀_mem.1
  have hhi : F^[n] u₀ < x + ((expandingDeg f ^ n : ℕ) : ℝ) :=
    hFn_per ▸ ((strictMono_of_one_lt_deriv hderiv).iterate n) hu₀_mem.2
  have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (k : ℝ))
  have hk_lt : k < ((expandingDeg f ^ n : ℕ) : ℤ) := by
    exact_mod_cast (by linarith : (k : ℝ) < ((expandingDeg f ^ n : ℕ) : ℝ))
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have hk_coe : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_ge
  rw [show expandingBranch F n k.toNat x = u₀ from
    hbij.1 (by rw [iterate_expandingBranch hderiv n k.toNat x, hk_coe]; linarith), hu₀_eq]

/-- Injectivity of the $K^n$ inverse-branch map $j \mapsto e(\psi_{n, j}(x))$ on
`Fin (expandingDeg f ^ n)`. -/
theorem injective_coe_expandingBranch_iterate {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (n : ℕ) (x : ℝ) :
    Function.Injective (fun j : Fin (expandingDeg f ^ n) ↦
      ((expandingBranch F n j.val x : ℝ) : UnitAddCircle)) := fun j₁ j₂ heq ↦ by
  have hderiv : ∀ t : ℝ, 1 < deriv F t := hf.one_lt_deriv_of_isCircleMapLift hF
  have hbij := (bijective_of_one_lt_deriv hderiv).iterate n
  have hsm_inv : StrictMono (expandingCircleLiftInv (F^[n])) := fun y₁ y₂ hy ↦ by
    by_contra! hle
    have hF_le := ((strictMono_of_one_lt_deriv hderiv).iterate n).monotone hle
    have hr : ∀ y, F^[n] (expandingCircleLiftInv (F^[n]) y) = y := fun y ↦ by
      rw [expandingCircleLiftInv_def]; exact Function.rightInverse_invFun hbij.2 y
    rw [hr y₂, hr y₁] at hF_le; linarith
  let t₀ : ℝ := expandingCircleLiftInv (F^[n]) x
  have hmem : ∀ j : Fin (expandingDeg f ^ n), expandingBranch F n j.val x ∈ Ico t₀ (t₀ + 1) :=
    fun j ↦ ⟨by
      rw [expandingBranch_apply]
      exact hsm_inv.monotone (by linarith [Nat.cast_nonneg (α := ℝ) j.val]), by
      rw [expandingBranch_apply, ← expandingCircleLiftInv_iterate_add_degree_pow hf hF n x]
      exact hsm_inv
        (by linarith [(by exact_mod_cast j.isLt : (j.val : ℝ) < (expandingDeg f : ℝ) ^ n)])⟩
  have happly := congr_arg (F^[n]) (UnitAddCircle.injOn_coe_Ico t₀ (hmem j₁) (hmem j₂) heq)
  rw [iterate_expandingBranch hderiv n j₁.val x,
    iterate_expandingBranch hderiv n j₂.val x] at happly
  exact Fin.ext (by exact_mod_cast (add_left_cancel happly))

/-- Exact $K$-branch decomposition of the single-step preimage fiber
`f ⁻¹' {(x : UnitAddCircle)}`. -/
theorem preimage_singleton_eq_image_expandingBranch {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ) :
    f ⁻¹' {(x : UnitAddCircle)} =
      ↑(Finset.image (fun j : Fin (expandingDeg f) ↦
        ((expandingBranch F 1 j.val x : ℝ) : UnitAddCircle)) Finset.univ) := by
  ext y
  have h := preimage_iterate_singleton_eq_image_expandingBranch hf hF 1 x
  simp only [Function.iterate_one] at h
  rw [h]
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_iff]
  simp only [pow_one]

/-- Injectivity of the $K$ single-step inverse-branch map $j \mapsto e(\psi_{1, j}(x))$ on
`Fin (expandingDeg f)`. -/
theorem injective_coe_expandingBranch {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ) :
    Function.Injective (fun j : Fin (expandingDeg f) ↦
      ((expandingBranch F 1 j.val x : ℝ) : UnitAddCircle)) := fun j₁ j₂ heq ↦ by
  have hinj := @injective_coe_expandingBranch_iterate _ _ hf _ hF 1 x
    ⟨j₁.val, by rw [pow_one]; exact j₁.isLt⟩ ⟨j₂.val, by rw [pow_one]; exact j₂.isLt⟩ heq
  exact Fin.ext (congrArg (Fin.val : Fin (expandingDeg f ^ 1) → ℕ) hinj)

/-- Finiteness of every iterated preimage fiber `f^[n] ⁻¹' {p}` for an expanding circle map $f$. -/
theorem finite_preimage_iterate_singleton {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) (p : UnitAddCircle) :
    (f^[n] ⁻¹' {p}).Finite := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [preimage_iterate_singleton_eq_image_expandingBranch hf
    (isCircleMapLift_circleMapLift hf.continuous) n x]
  exact Finset.finite_toSet _

/-- Finiteness of every single-step preimage fiber `f ⁻¹' {p}` for an expanding circle map $f$. -/
theorem finite_preimage_singleton {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (p : UnitAddCircle) : (f ⁻¹' {p}).Finite := by
  simpa using finite_preimage_iterate_singleton hf 1 p

/-- Cardinality of every iterated preimage fiber `f^[n] ⁻¹' {p}` equals `expandingDeg f ^ n`. -/
theorem ncard_preimage_iterate_singleton {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) (p : UnitAddCircle) :
    (f^[n] ⁻¹' {p}).ncard = expandingDeg f ^ n := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  have hF := isCircleMapLift_circleMapLift hf.continuous
  rw [preimage_iterate_singleton_eq_image_expandingBranch hf hF n x, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (injective_coe_expandingBranch_iterate hf hF n x),
    Finset.card_fin]

/-- Cardinality of every single-step preimage fiber `f ⁻¹' {p}` equals `expandingDeg f`. -/
theorem ncard_preimage_singleton {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (p : UnitAddCircle) :
    (f ⁻¹' {p}).ncard = expandingDeg f := by
  simpa using ncard_preimage_iterate_singleton hf 1 p

/-- Iterated preimage fiber sum identity in terms of the $K^n$ inverse branches. -/
theorem sum_preimage_iterate_singleton_eq {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (n : ℕ) (x : ℝ)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ y ∈ (finite_preimage_iterate_singleton hf n (x : UnitAddCircle)).toFinset, φ y =
      ∑ j : Fin (expandingDeg f ^ n), φ ((expandingBranch F n j.val x : ℝ) : UnitAddCircle) := by
  classical
  rw [show (finite_preimage_iterate_singleton hf n (x : UnitAddCircle)).toFinset =
      Finset.image (fun j : Fin (expandingDeg f ^ n) ↦
        ((expandingBranch F n j.val x : ℝ) : UnitAddCircle)) Finset.univ from by
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
      exact preimage_iterate_singleton_eq_image_expandingBranch hf hF n x,
    Finset.sum_image (fun _ _ _ _ heq ↦ injective_coe_expandingBranch_iterate hf hF n x heq)]

/-- Single-step preimage fiber sum identity in terms of the $K$ inverse branches. -/
theorem sum_preimage_singleton_eq {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ y ∈ (finite_preimage_singleton hf (x : UnitAddCircle)).toFinset, φ y =
      ∑ j : Fin (expandingDeg f), φ ((expandingBranch F 1 j.val x : ℝ) : UnitAddCircle) := by
  classical
  rw [show (finite_preimage_singleton hf (x : UnitAddCircle)).toFinset =
      Finset.image (fun j : Fin (expandingDeg f) ↦
        ((expandingBranch F 1 j.val x : ℝ) : UnitAddCircle)) Finset.univ from by
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
      exact preimage_singleton_eq_image_expandingBranch hf hF x,
    Finset.sum_image (fun _ _ _ _ heq ↦ injective_coe_expandingBranch hf hF x heq)]

end PreimageFibers

section MeasureOfMaximalEntropy

/-- Canonical measure of maximal entropy of a circle map $f : \mathbb{S} \to \mathbb{S}$,
defined as the pushforward of Haar measure `volume` on `UnitAddCircle` under the inverse
topological conjugacy `(expandingConjugacyHomeo f).symm`. -/
noncomputable def expandingCircleMME (f : UnitAddCircle → UnitAddCircle) : Measure UnitAddCircle :=
  Measure.map (expandingConjugacyHomeo f).symm volume

/-- Definitional equality for `Dynamics.expandingCircleMME`. -/
lemma expandingCircleMME_def (f : UnitAddCircle → UnitAddCircle) :
    expandingCircleMME f = Measure.map (expandingConjugacyHomeo f).symm volume := by rfl

/-- `expandingCircleMME f` is a probability measure for every circle map $f$. -/
theorem isProbabilityMeasure_expandingCircleMME (f : UnitAddCircle → UnitAddCircle) :
    IsProbabilityMeasure (expandingCircleMME f) := by
  rw [expandingCircleMME_def, Measure.isProbabilityMeasure_map_iff
    (expandingConjugacyHomeo f).symm.continuous.measurable.aemeasurable]
  infer_instance

/-- `expandingCircleMME f` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_expandingCircleMME (f : UnitAddCircle → UnitAddCircle) :
    Measure.IsOpenPosMeasure (expandingCircleMME f) := by
  rw [expandingCircleMME_def]
  exact (expandingConjugacyHomeo f).symm.continuous.isOpenPosMeasure_map
    (expandingConjugacyHomeo f).symm.surjective

/-- The inverse conjugacy `(expandingConjugacyHomeo f).symm` pushes `volume` forward to
`expandingCircleMME f`. -/
theorem measurePreserving_expandingConjugacyHomeo_symm (f : UnitAddCircle → UnitAddCircle) :
    MeasurePreserving (expandingConjugacyHomeo f).symm volume (expandingCircleMME f) :=
  ⟨(expandingConjugacyHomeo f).symm.continuous.measurable, rfl⟩

/-- The topological conjugacy `expandingConjugacyHomeo f` pushes `expandingCircleMME f` forward to
`volume`. -/
theorem measurePreserving_expandingConjugacyHomeo (f : UnitAddCircle → UnitAddCircle) :
    MeasurePreserving (expandingConjugacyHomeo f) (expandingCircleMME f) volume := by
  refine ⟨(expandingConjugacyHomeo f).continuous.measurable, ?_⟩
  rw [expandingCircleMME_def, Measure.map_map (expandingConjugacyHomeo f).continuous.measurable
    (expandingConjugacyHomeo f).symm.continuous.measurable, Homeomorph.self_comp_symm,
    Measure.map_id]

/-- For every expanding circle map $f$, `expandingCircleMME f` is $f$-invariant. -/
theorem measurePreserving_expandingCircleMME {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    MeasurePreserving f (expandingCircleMME f) (expandingCircleMME f) := by
  have hmp : MeasurePreserving ((expandingConjugacyHomeo f).symm ∘
      circleMulMap (expandingDeg f) ∘ expandingConjugacyHomeo f)
      (expandingCircleMME f) (expandingCircleMME f) :=
    (measurePreserving_expandingConjugacyHomeo_symm f).comp
      ((measurePreserving_circleMulMap (le_trans (by decide) hf.two_le_expandingDeg)).comp
        (measurePreserving_expandingConjugacyHomeo f))
  have hcomp : (⇑(expandingConjugacyHomeo f).symm ∘ circleMulMap (expandingDeg f) ∘
      ⇑(expandingConjugacyHomeo f)) = f := funext fun z ↦ by
    apply (expandingConjugacyHomeo f).injective; dsimp only [comp_apply]
    rw [(expandingConjugacyHomeo f).apply_symm_apply, expandingConjugacyHomeo_semiconj hf]
  exact ⟨hf.continuous.measurable, by nth_rw 1 [← hcomp]; exact hmp.map_eq⟩

/-- For every expanding circle map $f$, `(f, expandingCircleMME f)` is ergodic. -/
theorem ergodic_expandingCircleMME {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : Ergodic f (expandingCircleMME f) := by
  let e := (expandingConjugacyHomeo f).symm.toMeasurableEquiv
  have he : MeasurePreserving e volume (expandingCircleMME f) := by
    simpa [e] using measurePreserving_expandingConjugacyHomeo_symm f
  have hconj : (⇑e ∘ circleMulMap (expandingDeg f) ∘ ⇑e.symm) = f := funext fun z ↦ by
    dsimp only [e, comp_apply, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.toMeasurableEquiv_symm_coe, Homeomorph.symm_symm]
    apply (expandingConjugacyHomeo f).injective
    rw [(expandingConjugacyHomeo f).apply_symm_apply, expandingConjugacyHomeo_semiconj hf]
  nth_rw 1 [← hconj]
  exact (he.ergodic_conjugate_iff (f := circleMulMap (expandingDeg f))).mpr
    (ergodic_circleMulMap hf.two_le_expandingDeg)

private lemma sum_preimage_singleton_conj_coe {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E)
    (x : ℝ) :
    ∑ y ∈ (finite_preimage_singleton hf
        ((expandingConjugacyHomeo f).symm (x : UnitAddCircle))).toFinset, φ y =
      ∑ j : Fin (expandingDeg f),
        φ ((expandingConjugacyHomeo f).symm
          ((((x + (j.val : ℝ)) / (expandingDeg f : ℝ) : ℝ) : UnitAddCircle))) := by
  classical
  let K := expandingDeg f
  have hK_pos : (0 : ℝ) < K :=
    by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hf.two_le_expandingDeg)
  let h := expandingConjugacyHomeo f
  let g : Fin K → UnitAddCircle :=
    fun j ↦ h.symm ((((x + (j.val : ℝ)) / (K : ℝ) : ℝ) : UnitAddCircle))
  have hinj_coe : Function.Injective
      (fun j : Fin K ↦ (((x + (j.val : ℝ)) / (K : ℝ) : ℝ) : UnitAddCircle)) := fun j₁ j₂ heq ↦ by
    have hmem : ∀ j : Fin K,
        (x + (j.val : ℝ)) / (K : ℝ) ∈ Ico (x / (K : ℝ)) (x / (K : ℝ) + 1) := fun j ↦ by
      have hj : (j.val : ℝ) / (K : ℝ) < 1 := (div_lt_one hK_pos).mpr (by exact_mod_cast j.isLt)
      exact ⟨(div_le_div_iff_of_pos_right hK_pos).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) j.val]),
        by rw [add_div]; linarith⟩
    exact Fin.ext (by exact_mod_cast add_left_cancel ((div_left_inj₀ hK_pos.ne').mp
      (UnitAddCircle.injOn_coe_Ico (x / K) (hmem j₁) (hmem j₂) heq)))
  have hset : (finite_preimage_singleton hf (h.symm (x : UnitAddCircle))).toFinset =
      Finset.image g Finset.univ := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
    ext z; simp only [mem_preimage, mem_singleton_iff, Finset.coe_image, Finset.mem_coe,
      Finset.mem_univ, true_and, mem_image]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hmul : circleMulMap K (h z) = (x : UnitAddCircle) := by
        rw [← expandingConjugacyHomeo_semiconj hf, hz, h.apply_symm_apply]
      let u₀ : ℝ := (AddCircle.equivIco (1 : ℝ) (x / (K : ℝ)) (h z) : ℝ)
      have hu₀_mem := (AddCircle.equivIco (1 : ℝ) (x / (K : ℝ)) (h z)).property
      have hu₀_coe : (u₀ : UnitAddCircle) = h z := AddCircle.coe_equivIco
      obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((K : ℝ) * u₀) x).mp
        (by rw [← circleMulMap_coe, hu₀_coe, hmul])
      have hlo : x ≤ (K : ℝ) * u₀ := (div_le_iff₀' hK_pos).mp hu₀_mem.1
      have hhi : (K : ℝ) * u₀ < x + (K : ℝ) := (lt_div_iff₀' hK_pos).mp
        (by rw [add_div, div_self hK_pos.ne']; exact hu₀_mem.2)
      have hm_ge : (0 : ℤ) ≤ m := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m : ℝ))
      have hm_lt : m < (K : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (K : ℝ))
      refine ⟨⟨m.toNat, by omega⟩, h.injective ?_⟩
      rw [h.apply_symm_apply]
      change (((x + ((m.toNat : ℕ) : ℝ)) / (K : ℝ) : ℝ) : UnitAddCircle) = h z
      rw [show (x + ((m.toNat : ℕ) : ℝ)) / (K : ℝ) = u₀ by
        have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_ge
        rw [this, eq_comm, eq_div_iff hK_pos.ne']; linarith, hu₀_coe]
    · rintro ⟨j, rfl⟩
      apply h.injective
      rw [expandingConjugacyHomeo_semiconj hf, h.apply_symm_apply, h.apply_symm_apply,
        circleMulMap_coe, mul_div_cancel₀ _ hK_pos.ne']
      simpa using UnitAddCircle.coe_add_int x j.val
  rw [hset, Finset.sum_image (fun _ _ _ _ heq ↦ hinj_coe (h.symm.injective heq))]

/-- Ruelle preimage-sum integral identity on `expandingCircleMME f` for any continuous function
`φ : UnitAddCircle → E` valued in a real normed vector space. -/
theorem integral_sum_preimage_expandingCircleMME {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : UnitAddCircle → E} (hφ : Continuous φ) :
    ∫ p : UnitAddCircle,
        (∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ y) ∂(expandingCircleMME f) =
      (expandingDeg f : ℝ) • ∫ p : UnitAddCircle, φ p ∂(expandingCircleMME f) := by
  let h := expandingConjugacyHomeo f
  let e : UnitAddCircle ≃ᵐ UnitAddCircle := h.symm.toMeasurableEquiv
  let K := expandingDeg f
  have hK_pos : (0 : ℝ) < K :=
    by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hf.two_le_expandingDeg)
  let ψ : UnitAddCircle → E := φ ∘ h.symm
  have hψ_cont : Continuous ψ := hφ.comp h.symm.continuous
  have hL :
      ∫ p : UnitAddCircle,
          (∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ y) ∂(expandingCircleMME f) =
        ∫ q : UnitAddCircle,
          (∑ y ∈ (finite_preimage_singleton hf (h.symm q)).toFinset, φ y) ∂volume := by
    rw [expandingCircleMME_def]; simpa [e] using MeasureTheory.integral_map_equiv e
      (fun p ↦ ∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ y)
  have hR : ∫ p : UnitAddCircle, φ p ∂(expandingCircleMME f) =
      ∫ q : UnitAddCircle, ψ q ∂volume := by
    rw [expandingCircleMME_def]; simpa [e, ψ] using MeasureTheory.integral_map_equiv e φ
  rw [hL, hR, ← UnitAddCircle.intervalIntegral_preimage 0,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have hcongr : ∀ x : ℝ,
      (∑ y ∈ (finite_preimage_singleton hf (h.symm (x : UnitAddCircle))).toFinset, φ y) =
        ∑ j : Fin K, ψ (((x / (K : ℝ) + (j.val : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)) := fun x ↦ by
    rw [sum_preimage_singleton_conj_coe hf φ x]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [ψ, comp_apply, h, K]; rw [add_div]
  simp_rw [hcongr]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin K)), IntervalIntegrable
      (fun a : ℝ ↦ ψ (((a / (K : ℝ) + (j.val : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)))
      volume 0 1 := fun j _ ↦
    (hψ_cont.comp ((AddCircle.continuous_mk' 1).comp
      ((continuous_id.div_const (K : ℝ)).add continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ j : Fin K,
      (∫ x in (0 : ℝ)..1, ψ (((x / (K : ℝ) + (j.val : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle))) =
        (K : ℝ) • ∫ u in ((j.val : ℝ) / (K : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (K : ℝ)),
          ψ (u : UnitAddCircle) := fun j ↦ by
    have hc := intervalIntegral.integral_comp_div_add
      (f := fun u : ℝ ↦ ψ (u : UnitAddCircle)) (a := (0 : ℝ)) (b := 1) hK_pos.ne'
      ((j.val : ℝ) / (K : ℝ))
    rw [zero_div, zero_add, add_comm (1 / (K : ℝ)) ((j.val : ℝ) / (K : ℝ)), ← add_div] at hc
    simpa [Nat.cast_add, Nat.cast_one] using hc
  have hadj : ∀ j < K, IntervalIntegrable (fun u : ℝ ↦ ψ (u : UnitAddCircle)) volume
      ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ)) := fun j _ ↦
    (hψ_cont.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _
  simp_rw [hterm]
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ∫ u in ((j : ℝ) / (K : ℝ))..(((j + 1 : ℕ) : ℝ) / (K : ℝ)), ψ (u : UnitAddCircle)) K,
    intervalIntegral.sum_integral_adjacent_intervals hadj,
    Nat.cast_zero, zero_div, div_self hK_pos.ne']

/-- Scalar real-valued version of the Ruelle preimage-sum integral identity on
`expandingCircleMME f`. -/
theorem integral_sum_preimage_expandingCircleMME_real {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) :
    ∫ p : UnitAddCircle,
        (∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ y) ∂(expandingCircleMME f) =
      (expandingDeg f : ℝ) * ∫ p : UnitAddCircle, φ p ∂(expandingCircleMME f) := by
  simpa only [smul_eq_mul] using integral_sum_preimage_expandingCircleMME hf hφ

end MeasureOfMaximalEntropy

section KAdicPartition

/-- The $m$-th $K$-adic half-open arc $[m / K^n, (m + 1) / K^n)$ projected to `UnitAddCircle`. -/
noncomputable def circleKAdicArc (K n m : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Ico ((m : ℝ) / (K : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n)

/-- Definitional equality for `Dynamics.circleKAdicArc`. -/
lemma circleKAdicArc_def (K n m : ℕ) :
    circleKAdicArc K n m =
      ((↑) : ℝ → UnitAddCircle) ''
        Ico ((m : ℝ) / (K : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n) := by rfl

/-- Membership characterization for `Dynamics.circleKAdicArc`. -/
@[simp, grind =] lemma mem_circleKAdicArc_iff (K n m : ℕ) (z : UnitAddCircle) :
    z ∈ circleKAdicArc K n m ↔
      ∃ x ∈ Ico ((m : ℝ) / (K : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n),
        (x : UnitAddCircle) = z := Iff.rfl

private lemma circleKAdicArc_subset_Ico_iff {K n m : ℕ} (hK : 1 ≤ K) (hm : m < K ^ n)
    (z : UnitAddCircle) :
    z ∈ circleKAdicArc K n m ↔
      (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈
        Ico ((m : ℝ) / (K : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n) := by
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast hK) n
  have hle1 : (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n) ≤ 1 := by
    rw [div_le_one hKn_pos]; exact_mod_cast (hm : m + 1 ≤ K ^ n)
  refine ⟨?_, fun hu ↦ ⟨_, hu, AddCircle.coe_equivIco⟩⟩
  rintro ⟨x, hx, rfl⟩
  have hx01 : x ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨(div_nonneg (Nat.cast_nonneg m) hKn_pos.le).trans hx.1, by linarith [hx.2, hle1]⟩
  exact (UnitAddCircle.injOn_coe_Ico 0 hx01
    (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)).property AddCircle.coe_equivIco.symm) ▸ hx

private lemma mem_circleKAdicArc_iff_floor {K n m : ℕ} (hK : 1 ≤ K) (hm : m < K ^ n)
    (z : UnitAddCircle) :
    z ∈ circleKAdicArc K n m ↔ ⌊(K : ℝ) ^ n * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)⌋ = (m : ℤ) := by
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast hK) n
  rw [circleKAdicArc_subset_Ico_iff hK hm z, mem_Ico, div_le_iff₀ hKn_pos, lt_div_iff₀ hKn_pos,
    mul_comm _ ((K : ℝ) ^ n), Int.floor_eq_iff]; simp [Nat.cast_add, Nat.cast_one]

private lemma circleKAdicArc_nonempty {K n m : ℕ} (hK : 1 ≤ K) :
    (circleKAdicArc K n m).Nonempty :=
  ⟨((((m : ℝ) / (K : ℝ) ^ n) : ℝ) : UnitAddCircle), (m : ℝ) / (K : ℝ) ^ n,
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m)
      (pow_pos (by exact_mod_cast hK) n)⟩, rfl⟩

private lemma pairwiseDisjoint_circleKAdicArc {K n : ℕ} (hK : 1 ≤ K) :
    ((Finset.univ : Finset (Fin (K ^ n))) : Set (Fin (K ^ n))).PairwiseDisjoint
      (fun m ↦ circleKAdicArc K n m.val) :=
  fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun z h₁ h₂ ↦ by
    rw [mem_circleKAdicArc_iff_floor hK m₁.isLt] at h₁
    rw [mem_circleKAdicArc_iff_floor hK m₂.isLt] at h₂
    exact hne (Fin.ext (by exact_mod_cast h₁.symm.trans h₂))

private lemma iUnion_circleKAdicArc_eq_univ {K n : ℕ} (hK : 1 ≤ K) :
    (⋃ m : Fin (K ^ n), circleKAdicArc K n m.val) = Set.univ := by
  ext z; simp only [mem_iUnion, mem_univ, iff_true]
  let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hu_mem : u ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).property
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast hK) n
  let m : ℤ := ⌊(K : ℝ) ^ n * u⌋
  have hm_ge : (0 : ℤ) ≤ m := Int.floor_nonneg.mpr (mul_nonneg hKn_pos.le hu_mem.1)
  have hm_lt : m < ((K ^ n : ℕ) : ℤ) := by
    have : (m : ℝ) < ((K ^ n : ℕ) : ℝ) :=
      (Int.floor_le _).trans_lt (by simpa using mul_lt_mul_of_pos_left hu_mem.2 hKn_pos)
    exact_mod_cast this
  exact ⟨⟨m.toNat, by omega⟩, (mem_circleKAdicArc_iff_floor hK (by omega) z).mpr
    (by rw [Int.toNat_of_nonneg hm_ge])⟩

/-- Every $K$-adic circle arc `circleKAdicArc K n m` is measurable in `UnitAddCircle`. -/
theorem measurableSet_circleKAdicArc (K n m : ℕ) : MeasurableSet (circleKAdicArc K n m) := by
  rw [← UnitAddCircle.measurableSet_quotient_iff, circleKAdicArc_def,
    show ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) ''
        Ico ((m : ℝ) / (K : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n)) =
      ⋃ k : ℤ, Ico ((m : ℝ) / (K : ℝ) ^ n + k) (((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n + k) from by
    ext u; simp only [mem_preimage, mem_image, mem_iUnion, mem_Ico]
    refine ⟨?_, fun ⟨k, hk1, hk2⟩ ↦
      ⟨u - k, ⟨by linarith, by linarith⟩, UnitAddCircle.coe_sub_int u k⟩⟩
    rintro ⟨x, hx, hxu⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x u).mp hxu
    exact ⟨-k, by push_cast; linarith [hx.1], by push_cast at hx ⊢; linarith [hx.2]⟩]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- Exact Haar measure `volume (circleKAdicArc K n m) = ENNReal.ofReal ((K : ℝ) ^ n)⁻¹` when
`2 ≤ K` and `m < K ^ n`. -/
theorem volume_circleKAdicArc {K : ℕ} (hK : 2 ≤ K) (n m : ℕ) (hm : m < K ^ n) :
    volume (circleKAdicArc K n m) = ENNReal.ofReal ((K : ℝ) ^ n)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 : m = 0 := by simpa using hm
    subst hm0
    rw [show circleKAdicArc K 0 0 = Set.univ from by
      simpa [circleKAdicArc_def] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0,
      measure_univ, pow_zero, inv_one, ENNReal.ofReal_one]
  · set a : ℝ := (m : ℝ) / (K : ℝ) ^ n
    set b : ℝ := ((m + 1 : ℕ) : ℝ) / (K : ℝ) ^ n
    have hKn2 : (2 : ℝ) ≤ (K : ℝ) ^ n := by exact_mod_cast le_trans hK (Nat.le_self_pow hn.ne' K)
    have hba : b - a = ((K : ℝ) ^ n)⁻¹ := by
      dsimp only [a, b]; push_cast; rw [← sub_div, add_sub_cancel_left, one_div]
    have hlt1 : b - a < 1 := by rw [hba, inv_lt_one_iff₀]; exact Or.inr (by linarith)
    set t : ℝ := (a + b - 1) / 2
    have hsub : Ico a b ⊆ Ioc t (t + 1) :=
      fun x hx ↦ ⟨by dsimp [t]; linarith [hx.1, hlt1], by dsimp [t]; linarith [hx.2, hlt1]⟩
    have hinj : InjOn ((↑) : ℝ → UnitAddCircle) (Ioc t (t + 1)) :=
      UnitAddCircle.injOn_coe_of_abs_sub_lt_one fun x hx y hy ↦
        abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hinter : (((↑) : ℝ → UnitAddCircle) ⁻¹' circleKAdicArc K n m) ∩ Ioc t (t + 1) =
        Ico a b := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_circleKAdicArc_iff]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hx⟩ ↦ (hinj (hsub hy) hx hyx) ▸ hy,
        fun hx ↦ ⟨⟨x, hx, rfl⟩, hsub hx⟩⟩
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) t (measurableSet_circleKAdicArc K n m),
      hinter, Real.volume_Ico, hba]

/-- Finite $K$-adic Markov partition of `UnitAddCircle` for `circleMulMap K` ($K \ge 2$). -/
noncomputable def mulMarkovPartition (K : ℕ) (hK : 2 ≤ K) :
    Finpartition (Set.univ : Set UnitAddCircle) where
  parts := @Finset.image _ _ (Classical.decEq _) (fun j : Fin K ↦ circleKAdicArc K 1 j.val)
    Finset.univ
  supIndep := by
    classical
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hA hB
    obtain ⟨j₁, rfl⟩ := hA; obtain ⟨j₂, rfl⟩ := hB
    let i₁ : Fin (K ^ 1) := ⟨j₁.val, by rw [pow_one]; exact j₁.isLt⟩
    let i₂ : Fin (K ^ 1) := ⟨j₂.val, by rw [pow_one]; exact j₂.isLt⟩
    exact pairwiseDisjoint_circleKAdicArc (K := K) (n := 1) (by omega)
      (Finset.mem_coe.mpr (Finset.mem_univ i₁)) (Finset.mem_coe.mpr (Finset.mem_univ i₂))
      fun h ↦ hAB (congrArg (fun j : Fin K ↦ circleKAdicArc K 1 j.val)
        (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h)))
  sup_parts := by
    classical
    rw [Finset.sup_id_set_eq_sUnion]
    ext z; simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    have hmem : z ∈ ⋃ j : Fin (K ^ 1), circleKAdicArc K 1 j.val := by
      rw [iUnion_circleKAdicArc_eq_univ (K := K) (n := 1) (by omega)]; exact Set.mem_univ z
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    exact ⟨circleKAdicArc K 1 j.val, ⟨⟨j.val, lt_of_lt_of_eq j.isLt (pow_one K)⟩, rfl⟩, hj⟩
  bot_notMem := by
    classical
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.bot_eq_empty]
    rintro ⟨j, hj⟩
    exact (circleKAdicArc_nonempty (K := K) (n := 1) (m := j.val) (by omega)).ne_empty hj

/-- Definitional equality for `Dynamics.mulMarkovPartition`. -/
lemma mulMarkovPartition_def (K : ℕ) (hK : 2 ≤ K) :
    (mulMarkovPartition K hK).parts =
      @Finset.image _ _ (Classical.decEq _) (fun j : Fin K ↦ circleKAdicArc K 1 j.val)
        Finset.univ := by rfl

/-- Range characterization of the parts of `Dynamics.mulMarkovPartition K hK`. -/
theorem parts_mulMarkovPartition {K : ℕ} (hK : 2 ≤ K) :
    ((mulMarkovPartition K hK).parts : Set (Set UnitAddCircle)) =
      Set.range (fun j : Fin K ↦ circleKAdicArc K 1 j.val) := by
  rw [mulMarkovPartition_def]; simp

/-- Every part of `mulMarkovPartition K hK` is measurable in `UnitAddCircle`. -/
theorem measurableSet_mulMarkovPartition {K : ℕ} (hK : 2 ≤ K) :
    ∀ A ∈ (mulMarkovPartition K hK).parts, MeasurableSet A := fun A hA ↦ by
  have hmem : A ∈ ((mulMarkovPartition K hK).parts : Set (Set UnitAddCircle)) := hA
  rw [parts_mulMarkovPartition hK] at hmem
  obtain ⟨j, rfl⟩ := hmem; exact measurableSet_circleKAdicArc K 1 j.val

private lemma injective_circleKAdicArc {K n : ℕ} (hK : 1 ≤ K) :
    Function.Injective (fun m : Fin (K ^ n) ↦ circleKAdicArc K n m.val) := fun m₁ m₂ heq ↦ by
  by_contra hne
  have hdisj := pairwiseDisjoint_circleKAdicArc (K := K) (n := n) hK
    (Finset.mem_coe.mpr (Finset.mem_univ m₁)) (Finset.mem_coe.mpr (Finset.mem_univ m₂)) hne
  dsimp only [onFun] at hdisj; dsimp only at heq; rw [heq] at hdisj
  exact (circleKAdicArc_nonempty hK).ne_empty (disjoint_self.mp hdisj)

private lemma inter_circleKAdicArc_preimage_eq {K : ℕ} (hK : 2 ≤ K) {n m : ℕ}
    (hm : m < K ^ n) (a : Fin K) :
    circleKAdicArc K 1 a.val ∩ (circleMulMap K ⁻¹' circleKAdicArc K n m) =
      circleKAdicArc K (n + 1) (a.val * K ^ n + m) := by
  have hK1 : 1 ≤ K := by omega
  have ha1 : a.val < K ^ 1 := by rw [pow_one]; exact a.isLt
  have hlt : a.val * K ^ n + m < K ^ (n + 1) := by rw [pow_succ']; nlinarith [a.isLt]
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < K)) n
  ext z
  let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hu_coe : (u : UnitAddCircle) = z := AddCircle.coe_equivIco
  have heqv (hba : (a.val : ℝ) ≤ (K : ℝ) * u ∧ (K : ℝ) * u < (a.val : ℝ) + 1) :
      (AddCircle.equivIco (1 : ℝ) 0 (circleMulMap K z) : ℝ) = (K : ℝ) * u - (a.val : ℝ) := by
    refine (UnitAddCircle.eq_equivIco_iff.mpr ⟨⟨by linarith [hba.1], by linarith [hba.2]⟩, ?_⟩).symm
    rw [← hu_coe, circleMulMap_coe]; simpa using UnitAddCircle.coe_sub_int ((K : ℝ) * u) a.val
  simp only [mem_inter_iff, mem_preimage, mem_circleKAdicArc_iff_floor hK1 ha1,
    mem_circleKAdicArc_iff_floor hK1 hlt]
  constructor
  · rintro ⟨ha, hmul⟩
    have ha' : ⌊(K : ℝ) * u⌋ = (a.val : ℤ) := by simpa using ha
    rw [mem_circleKAdicArc_iff_floor hK1 hm,
      heqv (by exact_mod_cast Int.floor_eq_iff.mp ha')] at hmul
    have hfl : ⌊(K : ℝ) ^ (n + 1) * u - ((a.val * K ^ n : ℕ) : ℤ)⌋ = (m : ℤ) := by
      convert hmul using 2; push_cast; rw [pow_succ']; ring
    rw [Int.floor_sub_intCast, sub_eq_iff_eq_add] at hfl
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_comm] using hfl
  · intro hfl
    have hfl' := Int.floor_eq_iff.mp hfl
    have hm_real : (m : ℝ) + 1 ≤ (K : ℝ) ^ n := by exact_mod_cast hm
    have ha_bounds : (a.val : ℝ) ≤ (K : ℝ) * u ∧ (K : ℝ) * u < (a.val : ℝ) + 1 := by
      have hlo : (a.val : ℝ) * (K : ℝ) ^ n ≤ (K : ℝ) ^ (n + 1) * u := by
        have := hfl'.1; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hhi : (K : ℝ) ^ (n + 1) * u < ((a.val : ℝ) + 1) * (K : ℝ) ^ n := by
        have := hfl'.2; push_cast at this; linarith
      rw [pow_succ'] at hlo hhi
      exact ⟨(mul_le_mul_iff_left₀ hKn_pos).mp (by linarith),
        (mul_lt_mul_iff_left₀ hKn_pos).mp (by linarith)⟩
    refine ⟨by rw [pow_one, Int.floor_eq_iff]; exact_mod_cast ha_bounds, ?_⟩
    rw [mem_circleKAdicArc_iff_floor hK1 hm, heqv ha_bounds]
    rw [show ⌊(K : ℝ) ^ n * ((K : ℝ) * u - (a.val : ℝ))⌋ =
        ⌊(K : ℝ) ^ (n + 1) * u - ((a.val * K ^ n : ℕ) : ℤ)⌋ by
      congr 1; push_cast; rw [pow_succ']; ring, Int.floor_sub_intCast, hfl]; push_cast; ring

/-- Exact $K^n$-arc description of the parts of the $n$-step dynamical refinement of
`mulMarkovPartition K hK`. -/
theorem parts_dynamicalRefinement_mulMarkovPartition {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    (((mulMarkovPartition K hK).dynamicalRefinement (circleMulMap K) n).parts :
        Set (Set UnitAddCircle)) =
      Set.range (fun m : Fin (K ^ n) ↦ circleKAdicArc K n m.val) := by
  have hK1 : 1 ≤ K := by omega
  induction n with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top (by
      rw [Set.bot_eq_empty]; exact Set.ne_empty_iff_nonempty.mpr ⟨0, Set.mem_univ 0⟩),
      Finset.coe_singleton]
    ext A; simp only [Set.mem_singleton_iff, Set.mem_range, Fin.exists_iff, pow_zero]
    refine ⟨?_, fun ⟨m, hm, h⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨0, Nat.zero_lt_one, by
        simpa [circleKAdicArc_def] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0⟩
    · have : m = 0 := by omega
      subst this h; simpa [circleKAdicArc_def] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  | succ n ih =>
    ext C
    simp only [Finset.mem_coe, Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf,
      Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image, Finset.mem_product, Prod.exists,
      Finpartition.mem_parts_preimage_iff, Set.mem_range]
    constructor
    · rintro ⟨_, A, B, ⟨hA, -, D, hD, rfl⟩, rfl⟩
      rw [← Finset.mem_coe, parts_mulMarkovPartition hK] at hA
      rw [← Finset.mem_coe, ih] at hD
      obtain ⟨a, rfl⟩ := hA; obtain ⟨m, rfl⟩ := hD
      rw [inter_circleKAdicArc_preimage_eq hK m.isLt a]
      exact ⟨⟨a.val * K ^ n + m.val, by rw [pow_succ']; nlinarith [a.isLt, m.isLt]⟩, rfl⟩
    · rintro ⟨m', rfl⟩
      let a : Fin K := ⟨m'.val / K ^ n, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using m'.isLt)⟩
      let m : Fin (K ^ n) := ⟨m'.val % K ^ n, Nat.mod_lt m'.val (Nat.pow_pos (by omega))⟩
      have hm'_eq : a.val * K ^ n + m.val = m'.val := by
        simpa [a, m, Nat.mul_comm] using Nat.div_add_mod' m'.val (K ^ n)
      have hne : circleKAdicArc K (n + 1) m'.val ≠ ∅ := (circleKAdicArc_nonempty hK1).ne_empty
      refine ⟨hne, circleKAdicArc K 1 a.val,
        circleMulMap K ⁻¹' circleKAdicArc K n m.val, ⟨?_, ?_⟩, ?_⟩
      · rw [← Finset.mem_coe, parts_mulMarkovPartition hK]; exact ⟨a, rfl⟩
      · refine ⟨fun he ↦ hne (by
          rw [← hm'_eq, ← inter_circleKAdicArc_preimage_eq hK m.isLt a, he, Set.inter_empty]),
          circleKAdicArc K n m.val, ?_, rfl⟩
        rw [← Finset.mem_coe, ih]; exact ⟨m, rfl⟩
      · rw [inter_circleKAdicArc_preimage_eq hK m.isLt a, hm'_eq]

/-- Cardinality of the $n$-step dynamical refinement of `mulMarkovPartition K hK` is `K ^ n`. -/
theorem card_parts_dynamicalRefinement_mulMarkovPartition {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    ((mulMarkovPartition K hK).dynamicalRefinement (circleMulMap K) n).parts.card = K ^ n := by
  rw [← Set.ncard_coe_finset, parts_dynamicalRefinement_mulMarkovPartition hK n,
    Set.ncard_range_of_injective (injective_circleKAdicArc (K := K) (n := n) (by omega)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma generateFrom_circleKAdicArc_eq_borel {K : ℕ} (hK : 2 ≤ K) :
    (inferInstance : MeasurableSpace UnitAddCircle) =
      MeasurableSpace.generateFrom
        {S : Set UnitAddCircle | S = ∅ ∨ ∃ n m : ℕ, m < K ^ n ∧ S = circleKAdicArc K n m} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := UnitAddCircle)]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hU_pre : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' U) :=
      hU.preimage (AddCircle.continuous_mk' 1)
    let I : Type := {p : ℕ × ℕ // p.2 < K ^ p.1 ∧ circleKAdicArc K p.1 p.2 ⊆ U}
    have : Countable I := Subtype.countable
    have hcov : U = ⋃ i : I, circleKAdicArc K i.val.1 i.val.2 := by
      refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.iUnion_subset fun i ↦ i.property.2)
      let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
      have hu_mem : u ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).property
      have hu_coe : (u : UnitAddCircle) = z := AddCircle.coe_equivIco
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_pre u (by simpa [hu_coe] using hz)
      have hinv_lt : (K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < K))
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        hinv_lt).eventually_lt_const hε).exists
      have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < K)) n
      let m : ℤ := ⌊(K : ℝ) ^ n * u⌋
      have hm_ge : (0 : ℤ) ≤ m := Int.floor_nonneg.mpr (mul_nonneg hKn_pos.le hu_mem.1)
      have hm_lt : m < ((K ^ n : ℕ) : ℤ) := by
        have hlt_r : (m : ℝ) < ((K ^ n : ℕ) : ℝ) :=
          (Int.floor_le _).trans_lt (by simpa using mul_lt_mul_of_pos_left hu_mem.2 hKn_pos)
        exact_mod_cast hlt_r
      have hm_coe : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_ge
      have hu_arc : u ∈ Ico ((m.toNat : ℝ) / (K : ℝ) ^ n)
          (((m.toNat + 1 : ℕ) : ℝ) / (K : ℝ) ^ n) := by
        have hfl := Int.floor_eq_iff.mp (rfl : m = ⌊(K : ℝ) ^ n * u⌋)
        rw [mem_Ico, div_le_iff₀ hKn_pos, lt_div_iff₀ hKn_pos, Nat.cast_add, Nat.cast_one, hm_coe]
        exact ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
      have hsubU : circleKAdicArc K n m.toNat ⊆ U := fun z' ⟨x, hx, hxz⟩ ↦ hxz ▸ hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have hlen : (((m.toNat + 1 : ℕ) : ℝ) / (K : ℝ) ^ n) - ((m.toNat : ℝ) / (K : ℝ) ^ n) =
            ((K : ℝ)⁻¹) ^ n := by
          rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, one_div, inv_pow]
        exact abs_lt.mpr ⟨by linarith [hx.1, hu_arc.2, hlen, hn],
          by linarith [hx.2, hu_arc.1, hlen, hn]⟩)
      exact Set.mem_iUnion.mpr ⟨⟨(n, m.toNat), (Int.toNat_lt hm_ge).mpr hm_lt, hsubU⟩,
        u, hu_arc, hu_coe⟩
    rw [hcov]
    exact MeasurableSet.iUnion fun i ↦
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i.val.1, i.val.2, i.property.1, rfl⟩)
  · rintro S (rfl | ⟨n, m, -, rfl⟩) <;>
      [exact MeasurableSet.empty; exact measurableSet_circleKAdicArc K n m]

private lemma measurable_circleMulMap (m : ℕ) : Measurable (circleMulMap m) :=
  (continuous_circleMulMap m).measurable

/-- The $K$-adic partition `mulMarkovPartition K hK` generates the Borel $\sigma$-algebra of
`UnitAddCircle` under `circleMulMap K`. -/
theorem generateFrom_mulMarkovPartition_eq {K : ℕ} (hK : 2 ≤ K) :
    (inferInstance : MeasurableSpace UnitAddCircle) =
      MeasurableSpace.generateFrom
        (⋃ j : ℕ, (((mulMarkovPartition K hK).preimage
          ((circleMulMap K)^[j])).parts : Set (Set UnitAddCircle))) := by
  let P := mulMarkovPartition K hK
  let T := circleMulMap K
  let Mgen := MeasurableSpace.generateFrom
    (⋃ j : ℕ, ((P.preimage (T^[j])).parts : Set (Set UnitAddCircle)))
  have hdyn_meas : ∀ n : ℕ, ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet[Mgen] A := by
    intro n; induction n with
    | zero =>
      intro A hA
      exact (by simpa using Finpartition.parts_top_subset Set.univ hA : A = Set.univ) ▸
        @MeasurableSet.univ UnitAddCircle Mgen
    | succ n ih =>
      intro A hA
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one] at hA
      simp only [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
        Finset.mem_product, Prod.exists] at hA
      obtain ⟨-, B, C, ⟨hB, hC⟩, rfl⟩ := hA
      exact @MeasurableSet.inter _ Mgen _ _ (ih _ hB)
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨n, hC⟩))
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
  · rw [generateFrom_circleKAdicArc_eq_borel hK]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (rfl | ⟨n, m, hm, rfl⟩)
    · exact @MeasurableSet.empty UnitAddCircle Mgen
    · refine hdyn_meas n _ ?_
      rw [← Finset.mem_coe, parts_dynamicalRefinement_mulMarkovPartition hK n]
      exact ⟨⟨m, hm⟩, rfl⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hS
    obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hj
    have hT := measurable_circleMulMap (K ^ j)
    rw [← circleMulMap_iterate] at hT
    exact hT (measurableSet_mulMarkovPartition hK B hB)

end KAdicPartition

section EntropyAndUniqueness

private lemma partitionEntropy_dynamicalRefinement_mulMarkovPartition_volume {K : ℕ}
    (hK : 2 ≤ K) (n : ℕ) :
    partitionEntropy volume ((mulMarkovPartition K hK).dynamicalRefinement (circleMulMap K) n) =
      (n : ℝ) * Real.log K := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let f : Fin (K ^ n) → Set UnitAddCircle := fun m ↦ circleKAdicArc K n m.val
  have hparts : ((mulMarkovPartition K hK).dynamicalRefinement (circleMulMap K) n).parts =
      Finset.univ.image f := by
    rw [← Finset.coe_inj, parts_dynamicalRefinement_mulMarkovPartition hK n,
      Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [partitionEntropy_def, hparts,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_circleKAdicArc (by omega) h)]
  have hterm : ∀ m : Fin (K ^ n),
      Real.negMulLog (volume.real (circleKAdicArc K n m.val)) =
        ((K : ℝ) ^ n)⁻¹ * ((n : ℝ) * Real.log K) := fun m ↦ by
    rw [MeasureTheory.measureReal_def, volume_circleKAdicArc hK n m.val m.isLt,
      ENNReal.toReal_ofReal (by positivity), Real.negMulLog, Real.log_inv, Real.log_pow]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hK_pos.ne'), one_mul]

/-- Exact Kolmogorov--Sinai entropy of the linear multiplication map `circleMulMap K` ($K \ge 2$)
with respect to Haar measure `volume`: $h_{\mathrm{vol}}(E_K) = \log K$. -/
theorem kolmogorovSinaiEntropy_circleMulMap_volume {K : ℕ} (hK : 2 ≤ K) :
    kolmogorovSinaiEntropy (circleMulMap K) volume = ENNReal.ofReal (Real.log K) := by
  have hmp := measurePreserving_circleMulMap (le_trans (by decide : 1 ≤ 2) hK)
  rw [hmp.kolmogorovSinaiEntropy_eq_of_generateFrom_eq (generateFrom_mulMarkovPartition_eq hK),
    dynamicalPartitionEntropy_def]
  have himg : ((fun n : ℕ ↦ partitionEntropy volume
      ((mulMarkovPartition K hK).dynamicalRefinement (circleMulMap K) n) / (n : ℝ)) ''
        Set.Ici 1) = {Real.log K} := by
    ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    refine ⟨fun ⟨n, hn, hx⟩ ↦ ?_, fun hx ↦ ⟨1, le_rfl, ?_⟩⟩
    · rw [partitionEntropy_dynamicalRefinement_mulMarkovPartition_volume hK n,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hx; exact hx.symm
    · rw [partitionEntropy_dynamicalRefinement_mulMarkovPartition_volume hK 1,
        Nat.cast_one, one_mul, div_one, hx]
  rw [himg, csInf_singleton]

/-- Variational upper bound: every `circleMulMap K`-invariant probability measure $\nu$ satisfies
$h_\nu(E_K) \le \log K$. -/
theorem kolmogorovSinaiEntropy_circleMulMap_le {K : ℕ} (hK : 2 ≤ K)
    {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (circleMulMap K) ν ν) :
    kolmogorovSinaiEntropy (circleMulMap K) ν ≤ ENNReal.ofReal (Real.log K) := by
  rw [hν.kolmogorovSinaiEntropy_eq_of_generateFrom_eq (generateFrom_mulMarkovPartition_eq hK)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hν.dynamicalPartitionEntropy_le_partitionEntropy (measurableSet_mulMarkovPartition hK)
  have h2 := partitionEntropy_le_log_card (μ := ν) (measurableSet_mulMarkovPartition hK)
  have hcard : (mulMarkovPartition K hK).parts.card = K := by
    simpa [Finpartition.dynamicalRefinement_one] using
      card_parts_dynamicalRefinement_mulMarkovPartition hK 1
  rw [hcard] at h2; exact h1.trans h2

private lemma isPiSystem_circleKAdicArc {K : ℕ} (hK : 2 ≤ K) :
    IsPiSystem
      {S : Set UnitAddCircle | S = ∅ ∨ ∃ n m : ℕ, m < K ^ n ∧ S = circleKAdicArc K n m} := by
  have hsub : ∀ {a b ma mb : ℕ}, a ≤ b → ma < K ^ a → mb < K ^ b →
      (circleKAdicArc K a ma ∩ circleKAdicArc K b mb).Nonempty →
      circleKAdicArc K b mb ⊆ circleKAdicArc K a ma := by
    intro a b ma mb hab hma hmb ⟨z, hz1, hz2⟩ z' hz'
    have hK1 : 1 ≤ K := by omega
    have hf1 := Int.floor_eq_iff.mp ((mem_circleKAdicArc_iff_floor hK1 hma z).mp hz1)
    have hf2 := Int.floor_eq_iff.mp ((mem_circleKAdicArc_iff_floor hK1 hmb z).mp hz2)
    have hf' := Int.floor_eq_iff.mp ((mem_circleKAdicArc_iff_floor hK1 hmb z').mp hz')
    push_cast at hf1 hf2 hf'
    let d : ℕ := b - a
    have hpow : (K : ℝ) ^ b = (K : ℝ) ^ a * (K : ℝ) ^ d := by rw [← pow_add, Nat.add_sub_of_le hab]
    have hKd_pos : (0 : ℝ) < (K : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < K)) d
    have hlo_nat : ma * K ^ d ≤ mb := Nat.lt_succ_iff.mp (by
      exact_mod_cast (show (ma : ℝ) * (K : ℝ) ^ d < (mb : ℝ) + 1 by
        have : (ma : ℝ) * (K : ℝ) ^ d ≤ (K : ℝ) ^ b * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) := by
          rw [hpow]; nlinarith [hf1.1, hKd_pos]
        linarith [hf2.2]) : ma * K ^ d < mb + 1)
    have hhi_nat : mb + 1 ≤ (ma + 1) * K ^ d := Nat.succ_le_of_lt (by
      exact_mod_cast (show (mb : ℝ) < ((ma : ℝ) + 1) * (K : ℝ) ^ d by
        have : (K : ℝ) ^ b * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) <
            ((ma : ℝ) + 1) * (K : ℝ) ^ d := by rw [hpow]; nlinarith [hf1.2, hKd_pos]
        linarith [hf2.1]) : mb < (ma + 1) * K ^ d)
    rw [mem_circleKAdicArc_iff_floor hK1 hma, Int.floor_eq_iff]; push_cast
    have hlo' : (ma : ℝ) * (K : ℝ) ^ d ≤ (K : ℝ) ^ b * (AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) :=
      le_trans (by exact_mod_cast hlo_nat) hf'.1
    have hhi' : (K : ℝ) ^ b * (AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) <
        ((ma : ℝ) + 1) * (K : ℝ) ^ d := lt_of_lt_of_le hf'.2 (by exact_mod_cast hhi_nat)
    rw [hpow] at hlo' hhi'
    exact ⟨(mul_le_mul_iff_right₀ hKd_pos).mp (by linarith),
      (mul_lt_mul_iff_right₀ hKd_pos).mp (by linarith)⟩
  rintro S₁ (rfl | ⟨n₁, m₁, hm₁, rfl⟩) S₂ (rfl | ⟨n₂, m₂, hm₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · rcases le_total n₁ n₂ with hle | hle
    · right; exact ⟨n₂, m₂, hm₂, Set.inter_eq_right.mpr (hsub hle hm₁ hm₂ hne)⟩
    · right; exact ⟨n₁, m₁, hm₁, Set.inter_eq_left.mpr
        (hsub hle hm₂ hm₁ (Set.inter_comm _ _ ▸ hne))⟩

/-- Uniqueness of the measure of maximal entropy for `circleMulMap K` ($K \ge 2$): Haar measure
`volume` is the unique `circleMulMap K`-invariant probability measure with entropy $\log K$. -/
theorem eq_volume_of_kolmogorovSinaiEntropy_circleMulMap_eq {K : ℕ} (hK : 2 ≤ K)
    {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (circleMulMap K) ν ν)
    (hent : kolmogorovSinaiEntropy (circleMulMap K) ν = ENNReal.ofReal (Real.log K)) :
    ν = volume := by
  let P := mulMarkovPartition K hK
  let T := circleMulMap K
  have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hd_eq : dynamicalPartitionEntropy T ν P = Real.log K := by
    rw [hν.kolmogorovSinaiEntropy_eq_of_generateFrom_eq (generateFrom_mulMarkovPartition_eq hK)]
      at hent
    exact (ENNReal.ofReal_eq_ofReal_iff (dynamicalPartitionEntropy_nonneg T P) hlog_nn).mp hent
  have hmeas_arc : ∀ n m : ℕ, m < K ^ n →
      ν (circleKAdicArc K n m) = volume (circleKAdicArc K n m) := fun n m hm ↦ by
    rw [volume_circleKAdicArc hK n m hm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hm0 : m = 0 := by simpa using hm
      subst hm0
      have huniv : circleKAdicArc K 0 0 = Set.univ := by
        simpa [circleKAdicArc_def] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0
      rw [huniv, measure_univ, pow_zero, inv_one, ENNReal.ofReal_one]
    · let Pn := P.dynamicalRefinement T n
      have hPn_meas : ∀ A ∈ Pn.parts, MeasurableSet A := fun _ ↦
        P.measurableSet_of_mem_dynamicalRefinement (measurableSet_mulMarkovPartition hK)
          hν.measurable n
      have hcard : Pn.parts.card = K ^ n := card_parts_dynamicalRefinement_mulMarkovPartition hK n
      have hcard_pos : (0 : ℝ) < (Pn.parts.card : ℝ) := by rw [hcard]; positivity
      have hlb : Real.log K ≤ partitionEntropy ν Pn / (n : ℝ) := by
        rw [← hd_eq, dynamicalPartitionEntropy_def]
        refine csInf_le ⟨0, fun _ ⟨j, _, hj⟩ ↦ hj ▸ div_nonneg (partitionEntropy_nonneg _)
          (Nat.cast_nonneg j)⟩ ⟨n, Set.mem_Ici.mpr hn, rfl⟩
      have hent_Pn : partitionEntropy ν Pn = Real.log (Pn.parts.card : ℝ) := by
        have hub := partitionEntropy_le_log_card (μ := ν) hPn_meas
        have hlog_card : Real.log (Pn.parts.card : ℝ) = (n : ℝ) * Real.log K := by
          rw [hcard, Nat.cast_pow, Real.log_pow]
        linarith [(le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hlb]
      have hsum1 : ∑ A ∈ Pn.parts, ν.real A = 1 := by
        have hsup : (⋃ A ∈ Pn.parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using Pn.sup_parts
        have huni := measureReal_biUnion_finset (μ := ν) (f := id)
          (fun A hA B hB hAB ↦ Pn.disjoint hA hB hAB) hPn_meas
        simpa [hsup, Measure.real] using huni.symm
      have hjen_eq : Real.negMulLog (∑ A ∈ Pn.parts, (Pn.parts.card : ℝ)⁻¹ • ν.real A) =
          ∑ A ∈ Pn.parts, (Pn.parts.card : ℝ)⁻¹ • Real.negMulLog (ν.real A) := by
        simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one]
        rw [← partitionEntropy_def, hent_Pn, Real.negMulLog, Real.log_inv]; ring
      have heq_all := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff
        (fun _ _ ↦ inv_pos.mpr hcard_pos)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun A _ ↦ (measureReal_nonneg : ν.real A ∈ Set.Ici (0 : ℝ)))).mp hjen_eq
      have harc_mem : circleKAdicArc K n m ∈ Pn.parts := by
        rw [← Finset.mem_coe, parts_dynamicalRefinement_mulMarkovPartition hK n]
        exact ⟨⟨m, hm⟩, rfl⟩
      have hreal : ν.real (circleKAdicArc K n m) = ((K : ℝ) ^ n)⁻¹ := by
        have hA := heq_all _ harc_mem
        simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one, hcard, Nat.cast_pow] at hA
        exact hA
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (circleKAdicArc K n m)),
        ← MeasureTheory.measureReal_def, hreal]
  refine MeasureTheory.ext_of_generate_finite
    {S : Set UnitAddCircle | S = ∅ ∨ ∃ n m : ℕ, m < K ^ n ∧ S = circleKAdicArc K n m}
    (generateFrom_circleKAdicArc_eq_borel hK) (isPiSystem_circleKAdicArc hK) ?_ (by simp)
  rintro S (rfl | ⟨n, m, hm, rfl⟩)
  · simp
  · exact hmeas_arc n m hm

private lemma measurePreserving_map_expandingConjugacyHomeo {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    {ν : Measure UnitAddCircle} (hν : MeasurePreserving f ν ν) :
    let e := (expandingConjugacyHomeo f).toMeasurableEquiv
    MeasurePreserving (circleMulMap (expandingDeg f)) (Measure.map e ν) (Measure.map e ν) := by
  intro e
  have hmul : Continuous (circleMulMap (expandingDeg f)) := continuous_circleMulMap _
  refine ⟨hmul.measurable, ?_⟩
  rw [Measure.map_map hmul.measurable e.measurable, show circleMulMap (expandingDeg f) ∘ ⇑e = ⇑e ∘ f
    from funext fun z ↦ (expandingConjugacyHomeo_semiconj hf z).symm,
    ← Measure.map_map e.measurable hν.measurable, hν.map_eq]

/-- Exact Kolmogorov--Sinai entropy of `expandingCircleMME f` for any expanding circle map $f$:
$h_{\mu_f}(f) = \log(\mathrm{expandingDeg}(f))$. -/
theorem kolmogorovSinaiEntropy_expandingCircleMME {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    kolmogorovSinaiEntropy f (expandingCircleMME f) =
      ENNReal.ofReal (Real.log (expandingDeg f)) := by
  let e := (expandingConjugacyHomeo f).toMeasurableEquiv
  have he : MeasurePreserving e (expandingCircleMME f) volume :=
    measurePreserving_expandingConjugacyHomeo f
  have hmp_mul :=
    measurePreserving_circleMulMap (le_trans (by decide : 1 ≤ 2) hf.two_le_expandingDeg)
  rw [(measurePreserving_expandingCircleMME hf).kolmogorovSinaiEntropy_congr_equiv hmp_mul he
      (expandingConjugacyHomeo_semiconj hf),
    kolmogorovSinaiEntropy_circleMulMap_volume hf.two_le_expandingDeg]

/-- Variational entropy upper bound for any $f$-invariant probability measure on `UnitAddCircle`. -/
theorem kolmogorovSinaiEntropy_le_of_isExpandingCircleMap {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν] (hν : MeasurePreserving f ν ν) :
    kolmogorovSinaiEntropy f ν ≤ ENNReal.ofReal (Real.log (expandingDeg f)) := by
  let e := (expandingConjugacyHomeo f).toMeasurableEquiv
  have : IsProbabilityMeasure (Measure.map e ν) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hmp := measurePreserving_map_expandingConjugacyHomeo hf hν
  rw [hν.kolmogorovSinaiEntropy_congr_equiv hmp ⟨e.measurable, rfl⟩
    (expandingConjugacyHomeo_semiconj hf)]
  exact kolmogorovSinaiEntropy_circleMulMap_le hf.two_le_expandingDeg hmp

/-- Uniqueness of the measure of maximal entropy for every $C^r$ ($r \ge 1$) expanding circle map
$f$: any $f$-invariant probability measure $\nu$ with $h_\nu(f) = \log(\mathrm{expandingDeg}(f))$
equals `expandingCircleMME f`. -/
theorem eq_expandingCircleMME_of_kolmogorovSinaiEntropy_eq {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν] (hν : MeasurePreserving f ν ν)
    (hent : kolmogorovSinaiEntropy f ν = ENNReal.ofReal (Real.log (expandingDeg f))) :
    ν = expandingCircleMME f := by
  let e := (expandingConjugacyHomeo f).toMeasurableEquiv
  have : IsProbabilityMeasure (Measure.map e ν) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hmp := measurePreserving_map_expandingConjugacyHomeo hf hν
  rw [hν.kolmogorovSinaiEntropy_congr_equiv hmp ⟨e.measurable, rfl⟩
    (expandingConjugacyHomeo_semiconj hf)] at hent
  have hvol := eq_volume_of_kolmogorovSinaiEntropy_circleMulMap_eq hf.two_le_expandingDeg hmp hent
  calc ν = Measure.map e.symm (Measure.map e ν) := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    _ = expandingCircleMME f := by rw [hvol, expandingCircleMME_def]; rfl

/-- Complete existence, maximality, and uniqueness theorem for the measure of maximal entropy
`expandingCircleMME f` of any $C^r$ ($r \ge 1$) expanding circle map $f$. -/
theorem isUniqueMME_expandingCircleMME {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    IsProbabilityMeasure (expandingCircleMME f) ∧
      MeasurePreserving f (expandingCircleMME f) (expandingCircleMME f) ∧
      kolmogorovSinaiEntropy f (expandingCircleMME f) =
        ENNReal.ofReal (Real.log (expandingDeg f)) ∧
      (∀ (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν],
        MeasurePreserving f ν ν →
          kolmogorovSinaiEntropy f ν ≤ ENNReal.ofReal (Real.log (expandingDeg f))) ∧
      (∀ (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν],
        MeasurePreserving f ν ν →
          kolmogorovSinaiEntropy f ν = ENNReal.ofReal (Real.log (expandingDeg f)) →
            ν = expandingCircleMME f) :=
  ⟨isProbabilityMeasure_expandingCircleMME f, measurePreserving_expandingCircleMME hf,
    kolmogorovSinaiEntropy_expandingCircleMME hf,
    fun _ _ hν ↦ kolmogorovSinaiEntropy_le_of_isExpandingCircleMap hf hν,
    fun _ _ hν hent ↦ eq_expandingCircleMME_of_kolmogorovSinaiEntropy_eq hf hν hent⟩

end EntropyAndUniqueness

section Witnesses

/-- Exact expanding degree `expandingDeg (circleMulMap K) = K` for every $K \in \mathbb{N}$. -/
theorem expandingDeg_circleMulMap (K : ℕ) : expandingDeg (circleMulMap K) = K := by
  have hlift : IsCircleMapLift (fun x : ℝ ↦ (K : ℝ) * x) (circleMulMap K) :=
    ⟨continuous_const.mul continuous_id, fun x ↦ (circleMulMap_coe K x).symm⟩
  have hd : circleLiftDegree (fun x : ℝ ↦ (K : ℝ) * x) = (K : ℤ) :=
    (eq_circleLiftDegree_of_map_add_one fun x ↦ by push_cast; ring).symm
  rw [expandingDeg_def, hlift.circleMapDegree_eq, hd]; simp

/-- For the linear multiplication map `circleMulMap K` ($K \ge 2$), `expandingCircleMME` coincides
with Haar measure `volume`. -/
theorem expandingCircleMME_circleMulMap {K : ℕ} (hK : 2 ≤ K) :
    expandingCircleMME (circleMulMap K) = volume := by
  have hf := isExpandingCircleMap_circleMulMap hK 1 le_rfl
  have hmp := measurePreserving_circleMulMap (le_trans (by decide : 1 ≤ 2) hK)
  have hent := kolmogorovSinaiEntropy_circleMulMap_volume hK
  nth_rw 2 [← expandingDeg_circleMulMap K] at hent
  exact (eq_expandingCircleMME_of_kolmogorovSinaiEntropy_eq hf hmp hent).symm

/-- Exact expanding degree `expandingDeg sinCosExpandingMap = 2`. -/
theorem expandingDeg_sinCosExpandingMap : expandingDeg sinCosExpandingMap = 2 := by
  let F : ℝ → ℝ := fun x ↦
    2 * x + (1 / 100 : ℝ) * (Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) - 1)
  have hlift : IsCircleMapLift F sinCosExpandingMap :=
    ⟨by fun_prop, fun x ↦ (sinCosExpandingMap_coe x).symm⟩
  have hd : circleLiftDegree F = (2 : ℤ) := by
    refine (eq_circleLiftDegree_of_map_add_one fun x ↦ ?_).symm
    dsimp only [F]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]; push_cast; ring
  rw [expandingDeg_def, hlift.circleMapDegree_eq, hd]; decide

/-- Ergodicity of the real-analytic non-linearizable expanding map `sinCosExpandingMap` with
respect to its measure of maximal entropy. -/
theorem ergodic_expandingCircleMME_sinCosExpandingMap :
    Ergodic sinCosExpandingMap (expandingCircleMME sinCosExpandingMap) :=
  ergodic_expandingCircleMME isExpandingCircleMap_sinCosExpandingMap

/-- Exact Kolmogorov--Sinai entropy $\log 2$ for `sinCosExpandingMap` on its MME. -/
theorem kolmogorovSinaiEntropy_sinCosExpandingMap_MME :
    kolmogorovSinaiEntropy sinCosExpandingMap (expandingCircleMME sinCosExpandingMap) =
      ENNReal.ofReal (Real.log 2) := by
  have h := kolmogorovSinaiEntropy_expandingCircleMME isExpandingCircleMap_sinCosExpandingMap
  rw [expandingDeg_sinCosExpandingMap] at h; norm_num at h; exact h

/-- Uniqueness of the measure of maximal entropy $\log 2$ for `sinCosExpandingMap`. -/
theorem isUniqueMME_sinCosExpandingMap {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving sinCosExpandingMap ν ν)
    (hent : kolmogorovSinaiEntropy sinCosExpandingMap ν = ENNReal.ofReal (Real.log 2)) :
    ν = expandingCircleMME sinCosExpandingMap := by
  have hlog : Real.log 2 = Real.log (expandingDeg sinCosExpandingMap) := by
    rw [expandingDeg_sinCosExpandingMap]; norm_num
  exact eq_expandingCircleMME_of_kolmogorovSinaiEntropy_eq
    isExpandingCircleMap_sinCosExpandingMap hν (hlog ▸ hent)

/-- Ruelle preimage-sum identity specialized to `sinCosExpandingMap`. -/
theorem integral_sum_preimage_sinCosExpandingMap {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) :
    ∫ p : UnitAddCircle,
        (∑ y ∈ (finite_preimage_singleton isExpandingCircleMap_sinCosExpandingMap p).toFinset,
          φ y) ∂(expandingCircleMME sinCosExpandingMap) =
      2 * ∫ p : UnitAddCircle, φ p ∂(expandingCircleMME sinCosExpandingMap) := by
  have h := integral_sum_preimage_expandingCircleMME_real isExpandingCircleMap_sinCosExpandingMap hφ
  rw [expandingDeg_sinCosExpandingMap] at h; norm_num at h; exact h

private lemma dirac_zero_compl_eq_zero :
    Measure.dirac (0 : UnitAddCircle) ({0}ᶜ : Set UnitAddCircle) = 0 := by simp

/-- Non-MME witness: the atomic Dirac measure at $0$ never equals `expandingCircleMME f`. -/
theorem dirac_zero_ne_expandingCircleMME (f : UnitAddCircle → UnitAddCircle) :
    Measure.dirac (0 : UnitAddCircle) ≠ expandingCircleMME f := fun heq ↦ by
  have hne_pt : (((1 / 2 : ℝ) : UnitAddCircle)) ≠ 0 := by
    rw [ne_eq, AddCircle.coe_eq_zero_iff (1 : ℝ)]
    rintro ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk2 : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  have hpos := (isOpenPosMeasure_expandingCircleMME f).open_pos ({0}ᶜ : Set UnitAddCircle)
    isOpen_compl_singleton ⟨_, hne_pt⟩
  rw [← heq, dirac_zero_compl_eq_zero] at hpos
  exact hpos rfl

end Witnesses

end Dynamics

end
