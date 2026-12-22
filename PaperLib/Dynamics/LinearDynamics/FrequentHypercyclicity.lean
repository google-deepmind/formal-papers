module

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Criterion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Frequent Hypercyclicity, Linear Devaney Chaos, and Criteria

This module develops continuous-linear-operator Devaney chaos bridges and criteria (reusing the
canonical `Dynamics.IsDevaneyChaotic` and the core definitions in
`PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Basic`), conjugacy invariance helpers,
the subset-map Hypercyclicity Criterion, the ambient-map wrapper for the Frequent Hypercyclicity
Criterion (`PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Criterion`), the ergodic
implication for full-support Borel probability measures, and concrete Banach-space and real
witnesses.

## Main declarations

- `Dynamics.isDevaneyChaotic_clm_iff_isHypercyclic`,
  `Dynamics.IsDevaneyChaotic.of_continuousLinearEquiv`,
  `Dynamics.span_rootOfUnity_eigenvectors_subset_periodicPts`,
  `Dynamics.isDevaneyChaotic_of_isHypercyclic_of_dense_span_rootOfUnity_eigenvectors`.
- `Dynamics.IsHypercyclicVector.of_continuousLinearEquiv`,
  `Dynamics.IsHypercyclic.of_continuousLinearEquiv`,
  `Dynamics.IsFrequentlyHypercyclicVector.of_continuousLinearEquiv`,
  `Dynamics.IsFrequentlyHypercyclic.of_continuousLinearEquiv`.
- `Dynamics.isHypercyclic_of_dense_tendsto_zero_on`,
  `Dynamics.isFrequentlyHypercyclic_of_criterion`,
  `Dynamics.ae_isFrequentlyHypercyclicVector_of_ergodic`,
  `Dynamics.isFrequentlyHypercyclic_of_ergodic`.
- `Dynamics.exists_isFrequentlyHypercyclic_and_isDevaneyChaotic_lp`,
  `Dynamics.not_isFrequentlyHypercyclic_two_smul_id`,
  `Dynamics.not_isDevaneyChaotic_two_smul_id`.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section DevaneyAndFrequentHypercyclicity

/-- On a second-countable Baire $T_1$ topological vector space $X$ over a nontrivially normed
field $\mathbb{K}$, a continuous linear operator $T : X \to_L[\mathbb{K}] X$ is Devaney chaotic
if and only if it is hypercyclic and has a dense set of periodic points in $X$. -/
theorem isDevaneyChaotic_clm_iff_isHypercyclic {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X] (T : X →L[𝕜] X) :
    IsDevaneyChaotic (⇑T) ↔ IsHypercyclic T ∧ Dense (Function.periodicPts (⇑T)) :=
  isDevaneyChaotic_clm_iff_of_tvs T

section PeriodicSpan

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

private lemma clm_pow_apply_of_eigen {T : X →L[𝕜] X} {μ : 𝕜} {x : X}
    (hx : T x = μ • x) (n : ℕ) : (T ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]

private def periodicPtsSubmodule (T : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := Function.periodicPts (⇑T)
  zero_mem' := Function.mem_periodicPts.mpr
    ⟨1, Nat.one_pos, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  add_mem' := fun {y z} hy hz ↦ by
    obtain ⟨k₁, hk₁, hy₁⟩ := Function.mem_periodicPts.mp hy
    obtain ⟨k₂, hk₂, hz₂⟩ := Function.mem_periodicPts.mp hz
    refine Function.mem_periodicPts.mpr ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_add,
      clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate]
    exact congrArg₂ (· + ·) (hy₁.mul_const k₂) (hz₂.const_mul k₁)
  smul_mem' := fun c {y} hy ↦ by
    obtain ⟨k, hk, hyk⟩ := Function.mem_periodicPts.mp hy
    refine Function.mem_periodicPts.mpr ⟨k, hk, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_smul,
      clm_pow_apply_eq_iterate]
    exact congrArg (c • ·) hyk

/-- Every vector in the linear span of eigenvectors of $T$ whose eigenvalues are roots of unity
(i.e. $\mu^k = 1$ for some $k > 0$) is a periodic point of $T$. -/
theorem span_rootOfUnity_eigenvectors_subset_periodicPts (T : X →L[𝕜] X) :
    (Submodule.span 𝕜
      {x : X | ∃ (μ : 𝕜) (k : ℕ), 0 < k ∧ μ ^ k = 1 ∧ T x = μ • x} : Set X) ⊆
      Function.periodicPts (⇑T) := by
  refine SetLike.coe_subset_coe.mpr ((Submodule.span_le (p := periodicPtsSubmodule T)).mpr ?_)
  rintro y ⟨μ, k, hk, hμk, hTy⟩
  refine Function.mem_periodicPts.mpr ⟨k, hk, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate,
    clm_pow_apply_of_eigen hTy, hμk, one_smul]

end PeriodicSpan

/-- On a $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, a
hypercyclic continuous linear operator whose root-of-unity eigenvectors span a dense submodule
is Devaney chaotic. -/
theorem isDevaneyChaotic_of_isHypercyclic_of_dense_span_rootOfUnity_eigenvectors
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} (hT : IsHypercyclic T)
    (hdense : Dense (Submodule.span 𝕜
      {x : X | ∃ (μ : 𝕜) (k : ℕ), 0 < k ∧ μ ^ k = 1 ∧ T x = μ • x} : Set X)) :
    IsDevaneyChaotic (⇑T) :=
  isDevaneyChaotic_iff.mpr
    ⟨hT.isTopologicallyTransitive,
      hdense.mono (span_rootOfUnity_eigenvectors_subset_periodicPts T)⟩

end DevaneyAndFrequentHypercyclicity

section ConjugacyInvariance

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- Hypercyclic vectors are preserved under topological linear conjugacy. -/
theorem IsHypercyclicVector.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {x : X}
    (hx : IsHypercyclicVector T x) (e : X ≃L[𝕜] Y) (hconj : ∀ z : X, e (T z) = S (e z)) :
    IsHypercyclicVector S (e x) :=
  hx.map_conj hconj

/-- Hypercyclicity is preserved under topological linear conjugacy. -/
theorem IsHypercyclic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsHypercyclic T) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsHypercyclic S :=
  (isHypercyclic_iff_of_conjugate hconj).mp hT

/-- Linear Devaney chaos is preserved under topological linear conjugacy. -/
theorem IsDevaneyChaotic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsDevaneyChaotic (⇑T)) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsDevaneyChaotic (⇑S) :=
  (isDevaneyChaotic_iff_of_conjugate (e := e.toHomeomorph) hconj).mp hT

/-- Frequently hypercyclic vectors are preserved under topological linear conjugacy. -/
theorem IsFrequentlyHypercyclicVector.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    {x : X} (hx : IsFrequentlyHypercyclicVector T x) (e : X ≃L[𝕜] Y)
    (hconj : ∀ z : X, e (T z) = S (e z)) : IsFrequentlyHypercyclicVector S (e x) :=
  hx.map_conj hconj

/-- Frequent hypercyclicity is preserved under topological linear conjugacy. -/
theorem IsFrequentlyHypercyclic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsFrequentlyHypercyclic T) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsFrequentlyHypercyclic S :=
  (isFrequentlyHypercyclic_iff_of_conjugate hconj).mp hT

end ConjugacyInvariance

section SubsetHypercyclicityCriterion

/-- Hypercyclicity Criterion with right-inverse maps defined only on a dense subset $Y_0$:
if $T^{n_k} x \to 0$ on a dense set $X_0$, while $S_k(y) \to 0$ and $T^{n_k}(S_k(y)) \to y$
for every $y \in Y_0$ on a dense set $Y_0$, then $T$ is hypercyclic on any second-countable
Baire topological module with continuous addition. -/
theorem isHypercyclic_of_dense_tendsto_zero_on {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X] [ContinuousAdd X]
    {T : X →L[𝕜] X} {X₀ Y₀ : Set X} (hX₀ : Dense X₀) (hY₀ : Dense Y₀)
    {n : ℕ → ℕ} {S : ℕ → Y₀ → X}
    (hT0 : ∀ x ∈ X₀, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y : Y₀, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y : Y₀, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds (y : X))) :
    IsHypercyclic T := by
  classical
  let S' : ℕ → X → X := fun k y ↦ if hy : y ∈ Y₀ then S k ⟨y, hy⟩ else 0
  exact isHypercyclic_of_dense_tendsto_zero (n := n) (S := S') hX₀ hY₀ hT0
    (fun y hy ↦ by simpa [S', hy] using hS0 ⟨y, hy⟩)
    (fun y hy ↦ by simpa [S', hy] using hTS ⟨y, hy⟩)

end SubsetHypercyclicityCriterion

section FrequentHypercyclicityCriterion

variable {𝕜 X : Type*} [Semiring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
  [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

/-- **Frequent Hypercyclicity Criterion**: on a separable Banach space (or complete separable
normed module) $X$, if there exist a dense subset $X_0 \subseteq X$ and a map $S : X \to X$
preserving $X_0$ such that for every $x \in X_0$ the series $\sum_{n=0}^\infty T^n x$ and
$\sum_{n=0}^\infty S^{[n]} x$ converge unconditionally in $X$ and $T(S(x)) = x$, then $T$ is
frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_of_criterion {T : X →L[𝕜] X} {X₀ : Set X} (hX₀ : Dense X₀)
    {S : X → X} (hSX₀ : ∀ x ∈ X₀, S x ∈ X₀)
    (hT_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x)
    (hS_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (S^[n]) x)
    (hTS : ∀ x ∈ X₀, T (S x) = x) :
    IsFrequentlyHypercyclic T :=
  (satisfiesFrequentHypercyclicityCriterion_of_mapsTo hSX₀ hX₀ hT_sum hS_sum
    hTS).isFrequentlyHypercyclic

end FrequentHypercyclicityCriterion

section ErgodicFrequentHypercyclicity

private lemma birkhoffAverage_indicator_eq_prefixCard_div {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) (U : Set X) (n : ℕ)
    (x : X) :
    birkhoffAverage ℝ (⇑T) (U.indicator (1 : X → ℝ)) n x =
      (prefixCard {k : ℕ | (T ^ k) x ∈ U} n : ℝ) / (n : ℝ) := by
  classical
  rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, birkhoffSum]; congr 1
  rw [prefixCard_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← clm_pow_apply_eq_iterate, Set.indicator_apply]
  simp only [Pi.one_apply, Set.mem_ofPred_eq, Nat.cast_one]

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- If a continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a second-countable Borel
topological module is ergodic with respect to a full-support Borel probability measure $m$, then
$m$-almost every vector $x \in X$ is frequently hypercyclic for $T$. -/
theorem ae_isFrequentlyHypercyclicVector_of_ergodic {T : X →L[𝕜] X} {m : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure m] [m.IsOpenPosMeasure] (hT : Ergodic (⇑T) m) :
    ∀ᵐ x ∂m, IsFrequentlyHypercyclicVector T x := by
  let B : Set (Set X) := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  have hae : ∀ᵐ x ∂m, ∀ b : B,
      Filter.Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ (⇑T) (b.val.indicator 1) n x)
        Filter.atTop (nhds (m.real b.val)) :=
    MeasureTheory.ae_all_iff.mpr fun b ↦
      hT.ae_tendsto_birkhoffAverage_indicator_prob
        ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).measurableSet
  filter_upwards [hae] with x hx
  rw [isFrequentlyHypercyclicVector_iff]; intro U hU ⟨u, hu⟩
  obtain ⟨V, hV_basis, huV, hVU⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hu hU
  have hdens_V : lowerNaturalDensity {k : ℕ | (T ^ k) x ∈ V} = m.real V :=
    lowerNaturalDensity_eq_of_tendsto_prefixCard
      ((hx ⟨V, hV_basis, ⟨u, huV⟩⟩).congr fun n ↦
        birkhoffAverage_indicator_eq_prefixCard_div T V n x)
  have hmV_pos : 0 < m.real V := ENNReal.toReal_pos
    (((TopologicalSpace.isBasis_countableBasis X).isOpen hV_basis).measure_ne_zero m ⟨u, huV⟩)
    (MeasureTheory.measure_ne_top m V)
  exact lt_of_lt_of_le (hdens_V ▸ hmV_pos) (lowerNaturalDensity_mono fun _ hk ↦ hVU hk)

/-- If a continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a second-countable Borel
topological module is ergodic with respect to a full-support Borel probability measure $m$, then
$T$ is frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_of_ergodic {T : X →L[𝕜] X} {m : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure m] [m.IsOpenPosMeasure] (hT : Ergodic (⇑T) m) :
    IsFrequentlyHypercyclic T :=
  isFrequentlyHypercyclic_iff.mpr (ae_isFrequentlyHypercyclicVector_of_ergodic hT).exists

end ErgodicFrequentHypercyclicity

section NontrivialWitnesses

open scoped ENNReal

private noncomputable abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def lpForwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  let f : ComplexL2 → ℕ → ℂ := fun x n ↦ match n with | 0 => 0 | k + 1 => x k
  let hf : ∀ x, Memℓp (f x) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2, ← summable_nat_add_iff 1]; simpa [f] using (lp.memℓp x).summable h2
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨f x, hf x⟩
      map_add' := fun x y ↦ by
        ext n; rw [FunLike.coe_add, Pi.add_apply]
        cases n with | zero => exact (add_zero (0 : ℂ)).symm | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        cases n with | zero => exact (mul_zero c).symm | succ k => rfl }
    1 fun x ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul]; change ‖(⟨f x, hf x⟩ : ComplexL2)‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) ?_)
      rw [lp.coe_mk, ((hf x).summable h2).tsum_eq_zero_add]; simp [f]

private noncomputable def twoBackwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  (2 : ℂ) • lpBackwardShift ℂ 2

private noncomputable def halfForwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  (2 : ℂ)⁻¹ • lpForwardShift

private lemma satisfiesFrequentHypercyclicityCriterion_twoBackwardShift :
    SatisfiesFrequentHypercyclicityCriterion twoBackwardShift := by
  have hnorm_F (x : ComplexL2) : ‖lpForwardShift x‖ ≤ ‖x‖ := by
    have h1 : ‖lpForwardShift‖ ≤ 1 := by
      unfold lpForwardShift; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa only [one_mul] using (lpForwardShift.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))
  have hnorm_S : ∀ n (x : ComplexL2), ‖((⇑halfForwardShift)^[n]) x‖ ≤ (1 / (2 : ℝ)) ^ n * ‖x‖ := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply']
      change ‖(2 : ℂ)⁻¹ • lpForwardShift (((⇑halfForwardShift)^[n]) x)‖ ≤ _
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖lpForwardShift (((⇑halfForwardShift)^[n]) x)‖
          ≤ (2 : ℝ)⁻¹ * ((1 / (2 : ℝ)) ^ n * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((hnorm_F _).trans (ih x)) (by positivity)
        _ = (1 / (2 : ℝ)) ^ (n + 1) * ‖x‖ := by rw [pow_succ']; ring
  let X₀ : Set ComplexL2 := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  have hX₀_dense : Dense X₀ := fun x ↦
    mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Filter.Eventually.of_forall fun s ↦ ⟨s.sup (fun n ↦ n) + 1, fun n hn ↦ by
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 i (x i)
          (lt_of_le_of_lt (Finset.le_sup (f := fun j : ℕ ↦ j) hi) hn).ne'⟩)
  refine satisfiesFrequentHypercyclicityCriterion_of_mapsTo (B := ⇑halfForwardShift) ?_ hX₀_dense
    ?_ ?_ ?_
  · rintro x ⟨N, hxN⟩; refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change (2 : ℂ)⁻¹ * x m = 0; rw [hxN m (by omega), mul_zero]
  · rintro x ⟨N, hxN⟩
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
      ext k
      rw [twoBackwardShift, smul_pow, smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        lpBackwardShift_pow_apply, FunLike.coe_zero, Pi.zero_apply,
        hxN (k + n) (by simp only [Finset.mem_range, not_lt] at hn; omega), mul_zero]
  · intro x _
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right ‖x‖) (hnorm_S · x)
  · intro x _; ext n
    change (2 : ℂ) * ((2 : ℂ)⁻¹ * x n) = x n
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

/-- Positive Banach-space witness: the scaled backward shift `2 • backwardShift` on the
separable Hilbert space `ℓ²(ℕ, ℂ)` is both frequently hypercyclic and Devaney chaotic. -/
theorem exists_isFrequentlyHypercyclic_and_isDevaneyChaotic_lp :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsFrequentlyHypercyclic T ∧ IsDevaneyChaotic (⇑T) :=
  have : TopologicalSpace.SeparableSpace ComplexL2 :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  ⟨twoBackwardShift,
    satisfiesFrequentHypercyclicityCriterion_twoBackwardShift.isFrequentlyHypercyclic,
    satisfiesFrequentHypercyclicityCriterion_twoBackwardShift.isDevaneyChaotic⟩

private lemma not_isHypercyclic_two_smul_id :
    ¬ IsHypercyclic ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h; obtain ⟨x, hx⟩ := isHypercyclic_iff.mp h
  have hpow (n : ℕ) : (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ^ n) x = (2 : ℝ) ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [pow_succ', mul_assoc]
  rcases le_or_gt 0 x with hx0 | hx0
  · obtain ⟨_, hlt, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
      (Set.Iio (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩
    dsimp only at hlt; rw [Set.mem_Iio, hpow] at hlt
    exact not_lt_of_ge (mul_nonneg (by positivity) hx0) hlt
  · obtain ⟨_, hgt, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
      (Set.Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num⟩
    dsimp only at hgt; rw [Set.mem_Ioi, hpow] at hgt
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0.le) hgt

/-- Negative witness: `2 • id` on `ℝ` is not frequently hypercyclic. -/
theorem not_isFrequentlyHypercyclic_two_smul_id :
    ¬ IsFrequentlyHypercyclic ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
  fun h ↦ not_isHypercyclic_two_smul_id h.isHypercyclic

/-- Negative witness: `2 • id` on `ℝ` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_two_smul_id :
    ¬ IsDevaneyChaotic (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) :=
  fun h ↦ not_isHypercyclic_two_smul_id h.isHypercyclic

end NontrivialWitnesses

end Dynamics
