module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Schoenberg's Hilbert Embedding, Monotonicity, and Li–Weston Strictness Theorems

This module develops Schoenberg's Hilbert-space isometric embedding characterization of
$p$-negative type, the downward-monotonicity and closed-interval structure of negative-type
exponents, and Li–Weston's strictness theorem below the supremal exponent $\wp(X)$:

1. **Schoenberg's Hilbert-space embedding theorem
   (`Metric.isPNegativeType_iff_exists_hilbert_embedding`,
   `Metric.isPNegativeType_two_iff_exists_hilbert_isometry`,
   `Metric.two_le_supremalPNegativeType_iff_exists_hilbert_isometry`)**: for every
   $p \in \mathbb{R}$, a pseudometric space $(X, d)$ has $p$-negative type if and only if there
   exist a real Hilbert space $H$ (in the same universe as $X$) and $\Phi \colon X \to H$ with
   $\lVert \Phi(x) - \Phi(y) \rVert = d(x, y)^{p/2}$ for all $x, y \in X$; at $p = 2$, isometric
   embeddability into a real Hilbert space is equivalent to $2$-negative type and to
   $2 \le \wp(X)$. Every real inner-product space has $2$-negative type (hence $p$-negative type
   for $0 \le p \le 2$ and $2 \le \wp(H)$).
2. **Downward monotonicity and closed-interval structure (`Metric.IsPNegativeType.mono`,
   `Metric.isPNegativeType_of_lt_supremalPNegativeType`,
   `Metric.isPNegativeType_supremalPNegativeType`,
   `Metric.isPNegativeType_iff_le_supremalPNegativeType`,
   `Metric.setOf_isPNegativeType_eq_Icc`, `Metric.setOf_isPNegativeType_eq_Ici`)**: $q$-negative
   type implies $p$-negative type for $0 \le p \le q$ via Bernstein composition with $t \mapsto
   t^{p/q}$, and the set $\{p \ge 0 \mid X \text{ has } p\text{-negative type}\}$ equals
   $[0, \wp(X)]$ when $\wp(X) < \infty$ and $[0, \infty)$ when $\wp(X) = \infty$.
3. **Li–Weston strictness below $\wp(X)$ (`Metric.IsPNegativeType.isStrictPNegativeType_of_lt`,
   `Metric.isStrictPNegativeType_of_lt_supremalPNegativeType`)**: on any metric space $(X, d)$,
   $q$-negative type implies strict $p$-negative type for every $0 \le p < q$, via Schoenberg's
   exponential positivity and Bernstein's integral representation of $r \mapsto r^{p/q}$; hence
   $(X, d)$ has strict $p$-negative type for all $p \in [0, \wp(X))$.

## Main declarations

* `Metric.isPNegativeType_iff_exists_hilbert_embedding`,
  `Metric.isPNegativeType_two_iff_exists_hilbert_isometry`,
  `Metric.isPNegativeType_two_of_innerProductSpace`,
  `Metric.two_le_supremalPNegativeType_of_innerProductSpace`.
* `Metric.IsPNegativeType.mono`, `Metric.isPNegativeType_of_innerProductSpace`,
  `Metric.isPNegativeType_of_lt_supremalPNegativeType`,
  `Metric.isPNegativeType_supremalPNegativeType`,
  `Metric.isPNegativeType_iff_le_supremalPNegativeType`,
  `Metric.setOf_isPNegativeType_eq_Icc`, `Metric.setOf_isPNegativeType_eq_Ici`,
  `Metric.two_le_supremalPNegativeType_iff_exists_hilbert_isometry`.
* `Metric.IsPNegativeType.isStrictPNegativeType_of_lt`,
  `Metric.isStrictPNegativeType_of_lt_supremalPNegativeType`,
  `Metric.isStrictPNegativeType_of_innerProductSpace`.

## References

* Ian Doust, Anthony Weston, *Polygonal equalities and $p$-negative type*, arXiv:2404.06658
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Metric

universe u

/-! ### Schoenberg's Hilbert-Space Isometric Embedding Theorem -/

section HilbertEmbedding

private lemma posSemidef_basepointGram {X : Type u} [PseudoMetricSpace X] {p : ℝ}
    (hK : TauCeti.IsConditionallyNegDef (distPow p (X := X))) (x₀ : X) :
    Matrix.PosSemidef
      (fun x y : X ↦ (distPow p x x₀ + distPow p y x₀ - distPow p x y) / 2) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
  refine ⟨fun x y ↦ by simp only [star_trivial, distPow_comm p x y]; ring,
    fun {ι : Type} _ v c ↦ ?_⟩
  let S : ℝ := ∑ i : ι, c i
  let v' : Option ι → X := fun o ↦ o.elim x₀ v
  let c' : Option ι → ℝ := fun o ↦ o.elim (-S) c
  have hc' : ∑ o : Option ι, c' o = 0 := by
    rw [Fintype.sum_option]
    simp only [c', Option.elim_none, Option.elim_some, S, neg_add_cancel]
  have hnonpos : ∑ o₁ : Option ι, ∑ o₂ : Option ι, c' o₁ * c' o₂ * distPow p (v' o₁) (v' o₂) ≤ 0 :=
    hK.sum_nonpos v' hc'
  have hexp₁ : (∑ o₁ : Option ι, ∑ o₂ : Option ι, c' o₁ * c' o₂ * distPow p (v' o₁) (v' o₂)) =
      (∑ i : ι, ∑ j : ι, c i * c j * distPow p (v i) (v j)) -
        2 * S * (∑ i : ι, c i * distPow p (v i) x₀) := by
    simp only [Fintype.sum_option, v', c', Option.elim_none, Option.elim_some, distPow_self,
      mul_zero, zero_add, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, c i * -S * distPow p (v i) x₀) =
        -S * ∑ i : ι, c i * distPow p (v i) x₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ j : ι, -S * c j * distPow p x₀ (v j)) =
        -S * ∑ j : ι, c j * distPow p (v j) x₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [distPow_comm p x₀ (v j)]; ring
    rw [h1, h2]; ring
  have hexp₂ : 2 * (∑ i : ι, ∑ j : ι,
        star (c i) * ((distPow p (v i) x₀ + distPow p (v j) x₀ - distPow p (v i) (v j)) / 2) *
          c j) =
      2 * S * (∑ i : ι, c i * distPow p (v i) x₀) -
        ∑ i : ι, ∑ j : ι, c i * c j * distPow p (v i) (v j) := by
    have hterm (i j : ι) : 2 * (star (c i) *
          ((distPow p (v i) x₀ + distPow p (v j) x₀ - distPow p (v i) (v j)) / 2) * c j) =
        (c i * distPow p (v i) x₀) * c j + c i * (c j * distPow p (v j) x₀) -
          c i * c j * distPow p (v i) (v j) := by
      rw [star_trivial]; ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [S]; ring
  linarith

/-- **Schoenberg's Hilbert-space embedding theorem.** For every $p \in \mathbb{R}$, a pseudometric
space $(X, d)$ has $p$-negative type if and only if there exist a real Hilbert space $H$ (in the
same universe as $X$) and a map $\Phi \colon X \to H$ satisfying
$\lVert \Phi(x) - \Phi(y) \rVert = d(x, y)^{p/2}$ for all $x, y \in X$. -/
theorem isPNegativeType_iff_exists_hilbert_embedding {X : Type u} [PseudoMetricSpace X] {p : ℝ} :
    IsPNegativeType p X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), ∀ x y : X, ‖Φ x - Φ y‖ = distPow (p / 2) x y := by
  refine ⟨fun hX ↦ ?_, fun ⟨H, _, _, _, Φ, hΦ⟩ ↦ ?_⟩
  · by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      have hK : TauCeti.IsConditionallyNegDef (distPow p (X := X)) :=
        isPNegativeType_iff_isConditionallyNegDef.mp hX
      have hB := posSemidef_basepointGram hK x₀
      refine ⟨hB.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
        hB.kolmogorovFeature, fun x y ↦ ?_⟩
      refine (sq_eq_sq₀ (norm_nonneg _) (distPow_nonneg (p / 2) x y)).mp ?_
      rw [hB.norm_kolmogorovFeature_sub_sq x y, distPow_div_two_sq p x y]
      simp only [RCLike.re_to_real, distPow_self]
      ring
    · have : IsEmpty X := not_nonempty_iff.mp hne
      exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, fun x ↦ isEmptyElim x,
        fun x ↦ isEmptyElim x⟩
  · rw [isPNegativeType_iff_isConditionallyNegDef]
    refine (TauCeti.isConditionallyNegDef_norm_sub_sq (V := H).comp Φ).congr fun x y ↦ ?_
    rw [hΦ x y, distPow_div_two_sq p x y]

/-- **Schoenberg's isometric embedding theorem ($p = 2$).** A pseudometric space $(X, d)$ has
$2$-negative type if and only if it admits a distance-preserving map into a real Hilbert space
(which is automatically injective when $X$ is a metric space). -/
theorem isPNegativeType_two_iff_exists_hilbert_isometry {X : Type u} [PseudoMetricSpace X] :
    IsPNegativeType 2 X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), Isometry Φ := by
  rw [isPNegativeType_iff_exists_hilbert_embedding]
  refine exists_congr fun H ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun Φ ↦ ?_
  rw [isometry_iff_dist_eq]
  refine forall₂_congr fun x y ↦ ?_
  rw [dist_eq_norm, div_self two_ne_zero, distPow_one]

/-- Every real inner-product space (not necessarily separated or complete) has $2$-negative type.
-/
theorem isPNegativeType_two_of_innerProductSpace (H : Type*) [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsPNegativeType 2 H := by
  rw [isPNegativeType_iff_isConditionallyNegDef]
  refine (TauCeti.isConditionallyNegDef_norm_sub_sq (V := H)).congr fun x y ↦ ?_
  rw [distPow_of_pos two_pos, dist_eq_norm, ← Real.rpow_natCast, Nat.cast_ofNat]

/-- Every real inner-product space satisfies $2 \le \wp(H)$. -/
theorem two_le_supremalPNegativeType_of_innerProductSpace (H : Type*) [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : (2 : ℝ≥0∞) ≤ supremalPNegativeType H := by
  simpa only [ENNReal.ofReal_ofNat] using
    le_supremalPNegativeType_of_isPNegativeType (isPNegativeType_two_of_innerProductSpace H)

end HilbertEmbedding

/-! ### Schoenberg's Downward-Monotonicity and Closed-Interval Theorems -/

section MonotonicityAndInterval

/-- **Schoenberg's downward-monotonicity theorem.** If $0 \le p \le q$ and $(X, d)$ has
$q$-negative type, then $(X, d)$ has $p$-negative type. -/
theorem IsPNegativeType.mono {X : Type*} [PseudoMetricSpace X] {p q : ℝ}
    (hq : IsPNegativeType q X) (hp : 0 ≤ p) (hpq : p ≤ q) : IsPNegativeType p X := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact isPNegativeType_zero X
  · have hq_pos : 0 < q := hp_pos.trans_le hpq
    have hα₀ : 0 < p / q := div_pos hp_pos hq_pos
    have hα₁ : p / q ≤ 1 := (div_le_one hq_pos).mpr hpq
    rw [isPNegativeType_iff_isConditionallyNegDef] at hq ⊢
    refine ((TauCeti.isBernsteinFunction_rpow hα₀.le hα₁).isConditionallyNegDef_comp hq
      (distPow_nonneg q)).congr fun x y ↦ ?_
    rw [distPow_rpow q hα₀ x y, mul_div_cancel₀ p hq_pos.ne']

/-- Every real inner-product space has $p$-negative type for all $0 \le p \le 2$. -/
theorem isPNegativeType_of_innerProductSpace {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) : IsPNegativeType p H :=
  (isPNegativeType_two_of_innerProductSpace H).mono hp₀ hp₂

private lemma exists_gt_isPNegativeType_of_lt_supremalPNegativeType {X : Type*}
    [PseudoMetricSpace X] {p : ℝ} (hlt : ENNReal.ofReal p < supremalPNegativeType X) :
    ∃ q : ℝ, p < q ∧ IsPNegativeType q X := by
  rw [supremalPNegativeType_def] at hlt
  rcases lt_sSup_iff.mp hlt with ⟨_, ⟨q, ⟨_, hq⟩, rfl⟩, hpq⟩
  refine ⟨q, ?_, hq⟩
  by_contra h
  push Not at h
  exact hpq.not_ge (ENNReal.ofReal_le_ofReal h)

/-- Every exponent $p \ge 0$ strictly below $\wp(X)$ gives $p$-negative type. -/
theorem isPNegativeType_of_lt_supremalPNegativeType {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (hp : 0 ≤ p) (hlt : ENNReal.ofReal p < supremalPNegativeType X) : IsPNegativeType p X := by
  obtain ⟨q, hpq, hq⟩ := exists_gt_isPNegativeType_of_lt_supremalPNegativeType hlt
  exact hq.mono hp hpq.le

/-- When $\wp(X) < \infty$, the endpoint exponent $\wp(X)$ itself yields $\wp(X)$-negative type.
-/
theorem isPNegativeType_supremalPNegativeType {X : Type*} [PseudoMetricSpace X]
    (h : supremalPNegativeType X ≠ ⊤) :
    IsPNegativeType (supremalPNegativeType X).toReal X := by
  set w : ℝ := (supremalPNegativeType X).toReal
  have hw_nonneg : 0 ≤ w := ENNReal.toReal_nonneg
  rcases hw_nonneg.eq_or_lt with hw0 | hw_pos
  · rw [← hw0]; exact isPNegativeType_zero X
  · rw [isPNegativeType_iff]
    intro s ξ hξ
    have htend : Tendsto (fun p : ℝ ↦ ⟪pDistLin p s ξ, ξ⟫_ℝ) (𝓝[<] w)
        (𝓝 ⟪pDistLin w s ξ, ξ⟫_ℝ) :=
      (continuous_inner_pDistLin_self_left ξ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ p : ℝ in 𝓝[<] w, ⟪pDistLin p s ξ, ξ⟫_ℝ ≤ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hw_pos), self_mem_nhdsWithin] with p hp₀ hpw
      have hp0 : 0 < p := mem_Ioi.mp hp₀
      have hpw' : p < w := mem_Iio.mp hpw
      have hlt : ENNReal.ofReal p < supremalPNegativeType X := by
        rw [← ofReal_toReal_supremalPNegativeType h]
        exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mpr hpw'
      exact isPNegativeType_iff.mp (isPNegativeType_of_lt_supremalPNegativeType hp0.le hlt) s ξ hξ
    exact le_of_tendsto htend hev

/-- For every $p \ge 0$, a pseudometric space $X$ has $p$-negative type if and only if
$\mathrm{ofReal}(p) \le \wp(X)$. -/
theorem isPNegativeType_iff_le_supremalPNegativeType {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (hp : 0 ≤ p) :
    IsPNegativeType p X ↔ ENNReal.ofReal p ≤ supremalPNegativeType X := by
  refine ⟨le_supremalPNegativeType_of_isPNegativeType, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact isPNegativeType_of_lt_supremalPNegativeType hp hlt
  · have hne : supremalPNegativeType X ≠ ⊤ := by rw [← heq]; exact ENNReal.ofReal_ne_top
    simpa only [← heq, ENNReal.toReal_ofReal hp] using isPNegativeType_supremalPNegativeType hne

/-- **Schoenberg's closed-interval theorem (finite supremal exponent).** When $\wp(X) < \infty$,
the set of nonnegative negative-type exponents of $X$ is the closed interval $[0, \wp(X)]$. -/
theorem setOf_isPNegativeType_eq_Icc {X : Type*} [PseudoMetricSpace X]
    (h : supremalPNegativeType X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} = Set.Icc 0 (supremalPNegativeType X).toReal := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine and_congr_right fun hp ↦ ?_
  rw [isPNegativeType_iff_le_supremalPNegativeType hp, ENNReal.ofReal_le_iff_le_toReal h]

/-- **Schoenberg's closed-interval theorem (infinite supremal exponent).** When $\wp(X) = \infty$,
the set of nonnegative negative-type exponents of $X$ is $[0, \infty)$. -/
theorem setOf_isPNegativeType_eq_Ici {X : Type*} [PseudoMetricSpace X]
    (h : supremalPNegativeType X = ⊤) :
    {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} = Set.Ici 0 := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
  intro hp
  exact (isPNegativeType_iff_le_supremalPNegativeType hp).mpr (by rw [h]; exact le_top)

/-- **Schoenberg's Hilbert-embedding criterion via $\wp(X)$.** A pseudometric space $(X, d)$
satisfies $2 \le \wp(X)$ if and only if it admits a distance-preserving map into a real Hilbert
space (which is an isometric embedding whenever $X$ is a metric space). -/
theorem two_le_supremalPNegativeType_iff_exists_hilbert_isometry {X : Type u}
    [PseudoMetricSpace X] :
    (2 : ℝ≥0∞) ≤ supremalPNegativeType X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), Isometry Φ := by
  rw [← isPNegativeType_two_iff_exists_hilbert_isometry,
    isPNegativeType_iff_le_supremalPNegativeType zero_le_two, ENNReal.ofReal_ofNat]

end MonotonicityAndInterval

/-! ### Li–Weston Strictness Theorem Below $\wp(X)$ -/

section LiWestonStrictness

private lemma integrableOn_one_sub_exp_mul_rpow {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) (Ioi 0) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (mem_Ioi.mp ht).ne')
    exact continuousOn_const.sub (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).neg)).continuousOn
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ r * t ^ (-α)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < -α)).1.const_mul r
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have hnonneg : 0 ≤ 1 - Real.exp (-(t * r)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hr)))
    have hle : 1 - Real.exp (-(t * r)) ≤ t * r := by linarith [Real.add_one_le_exp (-(t * r))]
    have hpow_nonneg : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg hpow_nonneg)]
    calc (1 - Real.exp (-(t * r))) * t ^ (-α - 1)
        ≤ (t * r) * t ^ (-α - 1) := mul_le_mul_of_nonneg_right hle hpow_nonneg
      _ = r * (t ^ (1 : ℝ) * t ^ (-α - 1)) := by rw [Real.rpow_one]; ring
      _ = r * t ^ (-α) := by rw [← Real.rpow_add ht_pos]; ring_nf
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    have hnonneg : 0 ≤ 1 - Real.exp (-(t * r)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hr)))
    have hle : 1 - Real.exp (-(t * r)) ≤ 1 := by linarith [Real.exp_pos (-(t * r))]
    have hpow_nonneg : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg hpow_nonneg)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hpow_nonneg

private lemma bernsteinRpowConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-α - 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-α - 1)) (Ioi 0) := by
    simpa only [mul_one] using integrableOn_one_sub_exp_mul_rpow hα₀ hα₁ zero_le_one
  have hpos_on : ∀ t ∈ Ioi (0 : ℝ), 0 < (1 - Real.exp (-t)) * t ^ (-α - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)))
      (Real.rpow_pos_of_pos ht_pos _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-α - 1)) ∩
        Ioi 0 := fun t ht ↦ ⟨(hpos_on t ht).ne', ht⟩
    exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos_on t ht).le

private lemma integral_one_sub_exp_mul_rpow {α r : ℝ} (hα₀ : 0 < α) (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * t ^ (-α - 1) =
      (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-α - 1)) * r ^ α := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hα₀.ne']
  · have hcomp := MeasureTheory.integral_comp_mul_right_Ioi
      (fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-α - 1)) 0 hr_pos
    rw [zero_mul, smul_eq_mul] at hcomp
    have hsplit : (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * (t * r) ^ (-α - 1)) =
        (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) * r ^ (-α - 1) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.mul_rpow (mem_Ioi.mp ht).le hr_pos.le]; ring
    have hrpow_ne : r ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    refine mul_right_cancel₀ hrpow_ne ?_
    rw [← hsplit, hcomp, mul_assoc, ← Real.rpow_add hr_pos]
    have hexp : α + (-α - 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, mul_comm]

private lemma tendsto_expQuad_atTop {X : Type*} [MetricSpace X] (s : Finset X) (q : ℝ)
    (ξ : EuclideanSpace ℝ s) :
    Tendsto
      (fun t : ℝ ↦ ∑ x : s, ∑ y : s, Real.exp (-(t * distPow q x.val y.val)) * ξ.ofLp x * ξ.ofLp y)
      atTop (𝓝 (‖ξ‖ ^ 2)) := by
  classical
  have hlim : Tendsto
      (fun t : ℝ ↦ ∑ x : s, ∑ y : s, Real.exp (-(t * distPow q x.val y.val)) * ξ.ofLp x * ξ.ofLp y)
      atTop (𝓝 (∑ x : s, ∑ y : s, if x = y then (ξ.ofLp x) ^ 2 else 0)) := by
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [distPow_self, mul_zero, neg_zero, Real.exp_zero, one_mul, ↓reduceIte, ← sq]
      exact tendsto_const_nhds
    · simp only [hxy, ↓reduceIte]
      have hd_pos : 0 < distPow q x.val y.val := distPow_pos_of_ne q (Subtype.coe_ne_coe.mpr hxy)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * distPow q x.val y.val))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd_pos))
      simpa only [zero_mul] using (hexp.mul tendsto_const_nhds).mul tendsto_const_nhds
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← EuclideanSpace.real_norm_sq_eq]
    using hlim

/-- **Li–Weston strictness theorem.** On any metric space $(X, d)$, if $0 \le p < q$ and $(X, d)$
has $q$-negative type, then $(X, d)$ has strict $p$-negative type. -/
theorem IsPNegativeType.isStrictPNegativeType_of_lt {X : Type*} [MetricSpace X] {p q : ℝ}
    (hq : IsPNegativeType q X) (hp : 0 ≤ p) (hpq : p < q) : IsStrictPNegativeType p X := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact isStrictPNegativeType_zero X
  · have hq_pos : 0 < q := hp_pos.trans hpq
    set α : ℝ := p / q
    have hα₀ : 0 < α := div_pos hp_pos hq_pos
    have hα₁ : α < 1 := (div_lt_one hq_pos).mpr hpq
    set C : ℝ := ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-α - 1)
    have hC_pos : 0 < C := bernsteinRpowConst_pos hα₀ hα₁
    have hK : TauCeti.IsConditionallyNegDef (distPow q (X := X)) :=
      isPNegativeType_iff_isConditionallyNegDef.mp hq
    rw [isStrictPNegativeType_iff]
    intro s ξ hξ hne
    let G : ℝ → ℝ := fun t ↦
      ∑ x : s, ∑ y : s, Real.exp (-(t * distPow q x.val y.val)) * ξ.ofLp x * ξ.ofLp y
    have hG_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by
      have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp
        (hK.posSemidef_real_exp_of_nonneg ht)).2 (Subtype.val : s → X) ξ.ofLp
      refine hpsd.trans_eq <| Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_trivial]; ring
    have hzero_sum : (∑ x : s, ∑ y : s, ξ.ofLp x * ξ.ofLp y) = 0 := by
      have hfac : (∑ x : s, ∑ y : s, ξ.ofLp x * ξ.ofLp y) =
          (∑ x : s, ξ.ofLp x) * ∑ y : s, ξ.ofLp y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfac, EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ, zero_mul]
    have hG_eq (t : ℝ) :
        (∑ x : s, ∑ y : s,
          (ξ.ofLp x * ξ.ofLp y) * ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1))) =
          -(G t * t ^ (-α - 1)) := by
      have hsub : (∑ x : s, ∑ y : s, (1 - Real.exp (-(t * distPow q x.val y.val))) *
            ξ.ofLp x * ξ.ofLp y) = -G t := by
        have hterm (x y : s) : (1 - Real.exp (-(t * distPow q x.val y.val))) * ξ.ofLp x * ξ.ofLp y =
            ξ.ofLp x * ξ.ofLp y -
                Real.exp (-(t * distPow q x.val y.val)) * ξ.ofLp x * ξ.ofLp y := by
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, hzero_sum, zero_sub]; rfl
      calc (∑ x : s, ∑ y : s,
            (ξ.ofLp x * ξ.ofLp y) * ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1)))
          = (∑ x : s, ∑ y : s, (1 - Real.exp (-(t * distPow q x.val y.val))) *
              ξ.ofLp x * ξ.ofLp y) * t ^ (-α - 1) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = -(G t * t ^ (-α - 1)) := by rw [hsub, neg_mul]
    have hint_xy (x y : s) : IntegrableOn (fun t : ℝ ↦ (ξ.ofLp x * ξ.ofLp y) *
        ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1))) (Ioi 0) :=
      (integrableOn_one_sub_exp_mul_rpow hα₀ hα₁ (distPow_nonneg q x.val y.val)).const_mul _
    have hG_int : IntegrableOn (fun t : ℝ ↦ G t * t ^ (-α - 1)) (Ioi 0) := by
      have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ x : s, ∑ y : s,
          (ξ.ofLp x * ξ.ofLp y) * ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1)))
          (Ioi 0) :=
        integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_xy x y
      exact (hsum_int.congr_fun (fun t _ ↦ hG_eq t) measurableSet_Ioi).neg.congr_fun
        (fun t _ ↦ neg_neg _) measurableSet_Ioi
    have hC_quad : C * ⟪pDistLin p s ξ, ξ⟫_ℝ = -∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
      rw [inner_pDistLin_self, Finset.mul_sum]
      have hterm (x y : s) : C * (distPow p x y * ξ.ofLp x * ξ.ofLp y) =
          ∫ t in Ioi (0 : ℝ), (ξ.ofLp x * ξ.ofLp y) *
            ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1)) := by
        have hpow : distPow q x.val y.val ^ α = distPow p x y := by
          rw [distPow_rpow q hα₀ x.val y.val, mul_div_cancel₀ p hq_pos.ne',
            isometry_subtypeVal.distPow_comp p x y]
        rw [integral_const_mul, integral_one_sub_exp_mul_rpow hα₀ (distPow_nonneg q x.val y.val),
          hpow]; ring
      have hlhs : (∑ x : s, C * ∑ y : s, distPow p x y * ξ.ofLp x * ξ.ofLp y) =
          ∑ x : s, ∑ y : s, ∫ t in Ioi (0 : ℝ), (ξ.ofLp x * ξ.ofLp y) *
            ((1 - Real.exp (-(t * distPow q x.val y.val))) * t ^ (-α - 1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hterm x y
      rw [hlhs]
      simp_rw [← integral_finsetSum _ fun y _ ↦ hint_xy _ y]
      rw [← integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_xy x y]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hG_eq t, integral_neg]
    have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
      have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hev := (tendsto_expQuad_atTop s q ξ).eventually (Ici_mem_nhds (half_lt_self hnorm_pos))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨T₀, hT₀⟩ := hev
      set T : ℝ := max T₀ 1
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
      have hT_ge : T₀ ≤ T := le_max_left T₀ 1
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1)) (Ioi T) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hT_pos
      have hrpow_pos : 0 < ∫ t in Ioi T, t ^ (-α - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hT_pos]
        have heq : -T ^ (-α - 1 + 1) / (-α - 1 + 1) = T ^ (-α) / α := by
          have h1 : -α - 1 + 1 = -α := by ring
          rw [h1]; ring
        rw [heq]
        exact div_pos (Real.rpow_pos_of_pos hT_pos _) hα₀
      have hlower_pos : 0 < ∫ t in Ioi T, (‖ξ‖ ^ 2 / 2) * t ^ (-α - 1) := by
        rw [integral_const_mul]; exact mul_pos (half_pos hnorm_pos) hrpow_pos
      have hmono_on : (∫ t in Ioi T, (‖ξ‖ ^ 2 / 2) * t ^ (-α - 1)) ≤
          ∫ t in Ioi T, G t * t ^ (-α - 1) := by
        refine setIntegral_mono_on (hrpow_int.const_mul _)
          (hG_int.mono_set (Ioi_subset_Ioi hT_pos.le)) measurableSet_Ioi fun t ht ↦ ?_
        have ht_ge : T₀ ≤ t := hT_ge.trans (mem_Ioi.mp ht).le
        exact mul_le_mul_of_nonneg_right (hT₀ t ht_ge)
          (Real.rpow_nonneg (hT_pos.trans (mem_Ioi.mp ht)).le _)
      have hmono_set : (∫ t in Ioi T, G t * t ^ (-α - 1)) ≤
          ∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
        refine setIntegral_mono_set hG_int ?_
          (Eventually.of_forall fun _ ht ↦ Ioi_subset_Ioi hT_pos.le ht)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        exact mul_nonneg (hG_nonneg t ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
      exact hlower_pos.trans_le (hmono_on.trans hmono_set)
    nlinarith

/-- **Li–Weston strictness below $\wp(X)$.** Every metric space $(X, d)$ has strict $p$-negative
type for every $p \ge 0$ strictly below $\wp(X)$. -/
theorem isStrictPNegativeType_of_lt_supremalPNegativeType {X : Type*} [MetricSpace X] {p : ℝ}
    (hp : 0 ≤ p) (hlt : ENNReal.ofReal p < supremalPNegativeType X) :
    IsStrictPNegativeType p X := by
  obtain ⟨q, hpq, hq⟩ := exists_gt_isPNegativeType_of_lt_supremalPNegativeType hlt
  exact hq.isStrictPNegativeType_of_lt hp hpq

/-- Every separated real inner-product space has strict $p$-negative type for all
$0 \le p < 2$. -/
theorem isStrictPNegativeType_of_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p < 2) : IsStrictPNegativeType p H :=
  (isPNegativeType_two_of_innerProductSpace H).isStrictPNegativeType_of_lt hp₀ hp₂

end LiWestonStrictness

end Metric
