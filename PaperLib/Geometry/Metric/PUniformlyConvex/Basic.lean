module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Metric.HopfRinow

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $p$-Uniformly Convex Metric Spaces and Geodesic Uniqueness

Foundational theory of $p$-uniformly convex metric spaces (`Metric.IsPUniformlyConvexSpace`),
uniqueness of metric midpoints and constant-speed minimizing geodesic segments, the canonical
geodesic bicombing `Metric.pUniformGeodesic`, geodesic convexity of closed balls, $\mathrm{CAT}(0)$
and Hilbert space realizations ($p = 2, c = 2$), and concrete non-$\mathrm{CAT}(0)$ models and
counterexamples ($\mathbb{R}$ and $\ell_4^2$ with $p = 4, c = 1 / 2$, versus $\ell_1^2$).

## Main declarations

- `Metric.IsPUniformlyConvexSpace`: geodesic pseudometric space satisfying the $p$-uniform convexity
  inequality for $p \in (1, \infty)$ and $c > 0$, with `Metric.isPUniformlyConvexSpace_def`,
  `Metric.isPUniformlyConvexSpace_iff`, `Metric.IsPUniformlyConvexSpace.mono_const`, and
  `Metric.IsPUniformlyConvexSpace.of_exists_isGeodesicSegment`.
- `Metric.IsPUniformlyConvexSpace.isMetricMidpoint_subsingleton`,
  `Metric.IsPUniformlyConvexSpace.eqOn_of_isGeodesicSegment`: midpoint and geodesic uniqueness.
- `Metric.pUniformGeodesic`, `Metric.isGeodesicSegment_pUniformGeodesic`,
  `TauCeti.IsGeodesicSegment.eq_pUniformGeodesic`, `Metric.pUniformGeodesic_symm`,
  `Metric.continuous_pUniformGeodesic_apply`, `Metric.continuous_pUniformGeodesic`: canonical
  clamped geodesic bicombing and its continuity properties.
- `Metric.isGeodesicallyConvex_closedBall_of_isPUniformlyConvex`: closed balls are geodesically
  convex.
- `TauCeti.IsCATZeroSpace.toIsPUniformlyConvexSpace`,
  `Metric.isPUniformlyConvexSpace_innerProductSpace`, `Metric.isPUniformlyConvexSpace_real_four`,
  `Metric.isPUniformlyConvexSpace_piLp_four`, `Metric.not_isPUniformlyConvexSpace_piLp_one`:
  canonical $\mathrm{CAT}(0)$, inner product, $\ell_4^2$, and $\ell_1^2$ witnesses.

## References

* Arian Bërdëllima, Florian Lauster, D. Russell Luke, *$\alpha$-Firmly Nonexpansive Operators on
  Metric Spaces*, arXiv:2104.11302 (2021) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology ENNReal

namespace Metric

@[expose] public section

/-! ### Private analytic and geometric helpers -/

/-- Numerical `Fact` witness establishing `(1 : ℝ≥0∞) ≤ 4` for `PiLp 4`. -/
local instance instFactOneLeFourENNReal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private lemma real_four_rpow_ineq (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) * a + t * b) ^ 4 ≤
      (1 - t) * a ^ 4 + t * b ^ 4 - (1 / 4) * t * (1 - t) * (a - b) ^ 4 := by
  have hid :
      (1 - t) * a ^ 4 + t * b ^ 4 - ((1 - t) * a + t * b) ^ 4 -
        (1 / 4) * t * (1 - t) * (a - b) ^ 4 =
      t * (1 - t) * (a - b) ^ 2 *
        (((t - 1 / 2) * (a - b) - (a + b)) ^ 2 + (1 / 2) * (a + b) ^ 2) := by
    ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have ht0 : 0 ≤ t := ht.1
  have hnonneg :
      0 ≤ t * (1 - t) * (a - b) ^ 2 *
        (((t - 1 / 2) * (a - b) - (a + b)) ^ 2 + (1 / 2) * (a + b) ^ 2) := by
    positivity
  linarith

private lemma rpow_four_eq_pow (r : ℝ) : r ^ (4 : ℝ) = r ^ (4 : ℕ) := by
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast]

private lemma abs_rpow_four (r : ℝ) : |r| ^ (4 : ℝ) = r ^ (4 : ℕ) := by
  rw [rpow_four_eq_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma strictConvexSpace_piLp_four :
    StrictConvexSpace ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have h4_pos : (0 : ℝ) < (4 : ℝ≥0∞).toReal := by norm_num
  have hnorm4 (u : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
      ‖u‖ ^ (4 : ℕ) = (u 0) ^ 4 + (u 1) ^ 4 := by
    have hsum : ‖u‖ ^ (4 : ℝ) = ∑ i : Fin 2, ‖u i‖ ^ (4 : ℝ) := by
      rw [PiLp.norm_eq_sum h4_pos, ENNReal.toReal_ofNat, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) (by norm_num)]
    rw [← rpow_four_eq_pow, hsum, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_rpow_four, abs_rpow_four]
  have hid (a b : ℝ) : 0 ≤ 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 := by
    have h :
        8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
          (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by
      ring
    rw [h]
    positivity
  have htot :
      (8 * ((f 0) ^ 4 + (g 0) ^ 4) - (f 0 + g 0) ^ 4) +
        (8 * ((f 1) ^ 4 + (g 1) ^ 4) - (f 1 + g 1) ^ 4) = 0 := by
    have hf4 := hnorm4 f
    have hg4 := hnorm4 g
    have hfg4 := hnorm4 (f + g)
    simp only [PiLp.add_apply] at hfg4
    rw [hf, one_pow] at hf4
    rw [hg, one_pow] at hg4
    rw [h2] at hfg4
    linarith
  have heq_pt (a b : ℝ) (h0 : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 = 0) : a = b := by
    have h : (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.1 h with hsub | hsum
    · linarith [sq_eq_zero_iff.1 hsub]
    · have ha0 : a = 0 := by nlinarith [sq_nonneg (a + b), sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b), sq_nonneg a]
      rw [ha0, hb0]
  ext i
  fin_cases i
  · exact heq_pt (f 0) (g 0) (by linarith [hid (f 0) (g 0), hid (f 1) (g 1)])
  · exact heq_pt (f 1) (g 1) (by linarith [hid (f 0) (g 0), hid (f 1) (g 1)])

private lemma isMetricMidpoint_subsingleton_of_exists {p c : ℝ} {X : Type*} [MetricSpace X]
    (hp : 1 < p) (hc : 0 < c)
    (hex : ∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧
      ∀ z : X, ∀ t ∈ Icc (0 : ℝ) 1,
        dist z (γ t) ^ p ≤
          (1 - t) * dist z x ^ p + t * dist z y ^ p -
            (c / 2) * t * (1 - t) * dist x y ^ p)
    (x y : X) : {m : X | IsMetricMidpoint x m y}.Subsingleton := by
  intro m₁ hm₁ m₂ hm₂
  obtain ⟨σ, _, hσ_ineq⟩ := hex m₁ m₂
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound (z : X) (hz₁ : dist z m₁ = dist x y / 2) (hz₂ : dist z m₂ = dist x y / 2) :
      dist z (σ (1 / 2)) ^ p ≤ (dist x y / 2) ^ p - (c / 8) * dist m₁ m₂ ^ p := by
    have h := hσ_ineq z (1 / 2) hhalf
    rw [hz₁, hz₂] at h
    have hrhs :
        (1 - 1 / 2 : ℝ) * (dist x y / 2) ^ p + (1 / 2 : ℝ) * (dist x y / 2) ^ p -
          (c / 2) * (1 / 2) * (1 - 1 / 2) * dist m₁ m₂ ^ p =
          (dist x y / 2) ^ p - (c / 8) * dist m₁ m₂ ^ p := by
      ring
    linarith
  have hx := hbound x hm₁.dist_left hm₂.dist_left
  have hy := hbound y (by rw [dist_comm, hm₁.dist_right]) (by rw [dist_comm, hm₂.dist_right])
  have htri : dist x y ≤ dist x (σ (1 / 2)) + dist y (σ (1 / 2)) := by
    simpa only [dist_comm y (σ (1 / 2))] using dist_triangle x (σ (1 / 2)) y
  have hle : (dist x y / 2) ^ p ≤ (dist x y / 2) ^ p - (c / 8) * dist m₁ m₂ ^ p := by
    rcases le_total (dist x (σ (1 / 2))) (dist y (σ (1 / 2))) with hxy | hxy
    · have hhalf_le : dist x y / 2 ≤ dist y (σ (1 / 2)) := by linarith
      exact (Real.rpow_le_rpow (by positivity) hhalf_le hp0.le).trans hy
    · have hhalf_le : dist x y / 2 ≤ dist x (σ (1 / 2)) := by linarith
      exact (Real.rpow_le_rpow (by positivity) hhalf_le hp0.le).trans hx
  have hpow0 : dist m₁ m₂ ^ p = 0 := by
    have hnn : 0 ≤ dist m₁ m₂ ^ p := Real.rpow_nonneg dist_nonneg p
    nlinarith
  have hd0 : dist m₁ m₂ = 0 := (Real.rpow_eq_zero dist_nonneg hp0.ne').1 hpow0
  exact dist_eq_zero.1 hd0

private lemma eqOn_of_isMetricMidpoint_subsingleton {X : Type*} [MetricSpace X]
    (hsub : ∀ u v : X, {m : X | IsMetricMidpoint u m v}.Subsingleton)
    {γ₁ γ₂ : ℝ → X} {x y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  have hmid {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
      (heq : γ₁ u = γ₂ u) (heqv : γ₁ v = γ₂ v) :
      γ₁ ((u + v) / 2) = γ₂ ((u + v) / 2) := by
    have hm_eq : (u + v) / 2 = midpoint ℝ u v := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
      ring
    rw [hm_eq]
    have hm₁ : IsMetricMidpoint (γ₁ u) (γ₁ (midpoint ℝ u v)) (γ₁ v) :=
      isMetricMidpoint_iff.2
        ⟨hγ₁.dist_apply_apply_midpoint hu hv, hγ₁.dist_apply_midpoint_apply hu hv⟩
    have hm₂ : IsMetricMidpoint (γ₁ u) (γ₂ (midpoint ℝ u v)) (γ₁ v) := by
      rw [heq, heqv]
      exact isMetricMidpoint_iff.2
        ⟨hγ₂.dist_apply_apply_midpoint hu hv, hγ₂.dist_apply_midpoint_apply hu hv⟩
    exact hsub (γ₁ u) (γ₁ v) hm₁ hm₂
  have hdyadic (n : ℕ) : ∀ k : ℕ, k ≤ 2 ^ n →
      γ₁ ((k : ℝ) / 2 ^ n) = γ₂ ((k : ℝ) / 2 ^ n) := by
    induction n with
    | zero =>
        intro k hk
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hk) with rfl | rfl
        · simpa using hγ₁.source.trans hγ₂.source.symm
        · simpa using hγ₁.target.trans hγ₂.target.symm
    | succ n ih =>
        intro k hk
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          have heq : ((2 * m : ℕ) : ℝ) / 2 ^ (n + 1) = (m : ℝ) / 2 ^ n := by
            push_cast
            rw [pow_succ']
            ring
          rw [heq]
          exact ih m hm
        · have hm1 : m + 1 ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          have hm0 : m ≤ 2 ^ n := by omega
          have hu : (m : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm0) (by positivity)⟩
          have hv : ((m + 1 : ℕ) : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)⟩
          have havg : ((m : ℝ) / 2 ^ n + ((m + 1 : ℕ) : ℝ) / 2 ^ n) / 2 =
              ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
            push_cast
            rw [pow_succ']
            ring
          rw [← havg]
          exact hmid hu hv (ih m hm0) (ih (m + 1) hm1)
  intro t ht
  let a : ℕ → ℝ := fun n ↦ (Nat.floor (t * 2 ^ n) : ℝ) / 2 ^ n
  have ha_le (n : ℕ) : Nat.floor (t * 2 ^ n) ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    have h : t * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    simpa using h
  have ha_mem (n : ℕ) : a n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast ha_le n) (by positivity)⟩
  have ha_eq (n : ℕ) : γ₁ (a n) = γ₂ (a n) := hdyadic n _ (ha_le n)
  have ha_tendsto : Tendsto a atTop (𝓝 t) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · intro n
      have hlt : t * 2 ^ n - 1 < (Nat.floor (t * 2 ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)]
      have hdiv : (t * 2 ^ n - 1) / 2 ^ n ≤ a n :=
        div_le_div_of_nonneg_right hlt.le (by positivity)
      have hpow : t - (1 / 2 : ℝ) ^ n = (t * 2 ^ n - 1) / 2 ^ n := by
        rw [one_div, inv_pow]
        field_simp
      dsimp only
      linarith
    · intro n
      have hle : (Nat.floor (t * 2 ^ n) : ℝ) ≤ t * 2 ^ n :=
        Nat.floor_le (mul_nonneg ht.1 (by positivity))
      calc a n ≤ (t * 2 ^ n) / 2 ^ n := div_le_div_of_nonneg_right hle (by positivity)
        _ = t := by field_simp
  have hwithin : Tendsto a atTop (𝓝[Icc 0 1] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tendsto
      (Eventually.of_forall ha_mem)
  have hlim₁ : Tendsto (fun n ↦ γ₁ (a n)) atTop (𝓝 (γ₁ t)) :=
    (hγ₁.continuousOn t ht).tendsto.comp hwithin
  have hlim₂ : Tendsto (fun n ↦ γ₂ (a n)) atTop (𝓝 (γ₂ t)) :=
    (hγ₂.continuousOn t ht).tendsto.comp hwithin
  exact tendsto_nhds_unique hlim₁ (hlim₂.congr' (Eventually.of_forall fun n ↦ (ha_eq n).symm))

/-! ### $p$-Uniformly Convex Metric Spaces -/

/-- A geodesic pseudometric space $(X, d)$ is *$p$-uniformly convex with constant $c > 0$*
($1 < p$) if every constant-speed minimizing geodesic segment $\gamma$ from $x$ to $y$ obeys
$d(z, \gamma(t))^p \le (1 - t)\,d(z, x)^p + t\,d(z, y)^p - \frac{c}{2} t(1 - t)\,d(x, y)^p$
for all $z \in X$ and $t \in [0, 1]$. -/
class IsPUniformlyConvexSpace (p c : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- The convexity exponent satisfies $1 < p$. -/
  one_lt_p : 1 < p
  /-- The uniform convexity constant satisfies $0 < c$. -/
  c_pos : 0 < c
  /-- The $p$-uniform convexity inequality along every geodesic segment. -/
  dist_rpow_le : ∀ {x y z : X} {γ : ℝ → X}, TauCeti.IsGeodesicSegment γ x y →
    ∀ t ∈ Icc (0 : ℝ) 1,
      dist z (γ t) ^ p ≤
        (1 - t) * dist z x ^ p + t * dist z y ^ p - (c / 2) * t * (1 - t) * dist x y ^ p

/-- Logical characterization of `Metric.IsPUniformlyConvexSpace`. -/
@[grind =]
theorem isPUniformlyConvexSpace_iff {p c : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsPUniformlyConvexSpace p c X ↔
      TauCeti.IsGeodesicSpace X ∧ 1 < p ∧ 0 < c ∧
        ∀ {x y z : X} {γ : ℝ → X}, TauCeti.IsGeodesicSegment γ x y →
          ∀ t ∈ Icc (0 : ℝ) 1,
            dist z (γ t) ^ p ≤
              (1 - t) * dist z x ^ p + t * dist z y ^ p -
                (c / 2) * t * (1 - t) * dist x y ^ p :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.one_lt_p, h.c_pos, h.dist_rpow_le⟩,
    fun ⟨hgeo, hp, hc, hdist⟩ ↦
      { toIsGeodesicSpace := hgeo
        one_lt_p := hp
        c_pos := hc
        dist_rpow_le := hdist }⟩

/-- Definitional equality for `Metric.IsPUniformlyConvexSpace`. -/
theorem isPUniformlyConvexSpace_def (p c : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsPUniformlyConvexSpace p c X =
      (TauCeti.IsGeodesicSpace X ∧ 1 < p ∧ 0 < c ∧
        ∀ {x y z : X} {γ : ℝ → X}, TauCeti.IsGeodesicSegment γ x y →
          ∀ t ∈ Icc (0 : ℝ) 1,
            dist z (γ t) ^ p ≤
              (1 - t) * dist z x ^ p + t * dist z y ^ p -
                (c / 2) * t * (1 - t) * dist x y ^ p) :=
  propext isPUniformlyConvexSpace_iff

/-- Monotonicity of `Metric.IsPUniformlyConvexSpace` with respect to decreasing the convexity
constant $c' \in (0, c]$. -/
theorem IsPUniformlyConvexSpace.mono_const {p c c' : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsPUniformlyConvexSpace p c X) (hc' : 0 < c') (hle : c' ≤ c) :
    IsPUniformlyConvexSpace p c' X where
  toIsGeodesicSpace := h.toIsGeodesicSpace
  one_lt_p := h.one_lt_p
  c_pos := hc'
  dist_rpow_le {x y z γ} hγ t ht := by
    have hbase := h.dist_rpow_le (z := z) hγ t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hnonneg : 0 ≤ t * (1 - t) * dist x y ^ p :=
      mul_nonneg (mul_nonneg ht.1 h1t) (Real.rpow_nonneg dist_nonneg p)
    have hdiff :
        (c' / 2) * t * (1 - t) * dist x y ^ p ≤ (c / 2) * t * (1 - t) * dist x y ^ p := by
      have hmul : c' / 2 ≤ c / 2 := div_le_div_of_nonneg_right hle zero_le_two
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul hnonneg
    linarith

/-- If $p > 1$, $c > 0$, and every pair $x, y$ in a metric space $X$ is joined by at least one
constant-speed minimizing geodesic segment satisfying the $p$-uniform convexity inequality, then
every geodesic segment between $x$ and $y$ agrees with it on $[0, 1]$ and $X$ is $p$-uniformly
convex with constant $c$. -/
theorem IsPUniformlyConvexSpace.of_exists_isGeodesicSegment {p c : ℝ} {X : Type*} [MetricSpace X]
    (hp : 1 < p) (hc : 0 < c)
    (hex : ∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧
      ∀ z : X, ∀ t ∈ Icc (0 : ℝ) 1,
        dist z (γ t) ^ p ≤
          (1 - t) * dist z x ^ p + t * dist z y ^ p -
            (c / 2) * t * (1 - t) * dist x y ^ p) :
    IsPUniformlyConvexSpace p c X := by
  have hsub := isMetricMidpoint_subsingleton_of_exists hp hc hex
  refine
    { exists_isGeodesicSegment := fun x y ↦ ⟨(hex x y).choose, (hex x y).choose_spec.1⟩
      one_lt_p := hp
      c_pos := hc
      dist_rpow_le := fun {x y z γ} hγ t ht ↦ ?_ }
  obtain ⟨γ₀, hγ₀, hγ₀_ineq⟩ := hex x y
  have heq : γ t = γ₀ t := eqOn_of_isMetricMidpoint_subsingleton hsub hγ hγ₀ ht
  rw [heq]
  exact hγ₀_ineq z t ht

/-! ### Uniqueness of Midpoints and Canonical Geodesic Bicombings -/

section GeodesicBicombing

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- Canonical clamped geodesic bicombing $[x, y](t)$ in a geodesic space, extended outside $[0, 1]$
via `Set.projIcc`. -/
noncomputable def pUniformGeodesic (x y : X) (t : ℝ) : X :=
  (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose
    (projIcc (0 : ℝ) 1 zero_le_one t)

/-- Definitional equality for `Metric.pUniformGeodesic`. -/
theorem pUniformGeodesic_def (x y : X) (t : ℝ) :
    pUniformGeodesic x y t =
      (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose
        (projIcc (0 : ℝ) 1 zero_le_one t) :=
  (rfl)

/-- For every pair $x, y \in X$, `Metric.pUniformGeodesic x y` is a constant-speed minimizing
geodesic segment from $x$ to $y$. -/
theorem isGeodesicSegment_pUniformGeodesic (x y : X) :
    TauCeti.IsGeodesicSegment (pUniformGeodesic x y) x y := by
  refine (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.congr fun t ht ↦ ?_
  simp only [pUniformGeodesic_def, projIcc_of_mem zero_le_one ht]

/-- The canonical geodesic bicombing starts at $x$ at $t = 0$. -/
@[simp, grind =]
theorem pUniformGeodesic_zero (x y : X) : pUniformGeodesic x y 0 = x :=
  (isGeodesicSegment_pUniformGeodesic x y).source

/-- The canonical geodesic bicombing ends at $y$ at $t = 1$. -/
@[simp, grind =]
theorem pUniformGeodesic_one (x y : X) : pUniformGeodesic x y 1 = y :=
  (isGeodesicSegment_pUniformGeodesic x y).target

/-- Distance from the left endpoint along `Metric.pUniformGeodesic`. -/
theorem dist_pUniformGeodesic_source (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (pUniformGeodesic x y t) = t * dist x y :=
  (isGeodesicSegment_pUniformGeodesic x y).dist_source_apply ht

/-- Distance to the right endpoint along `Metric.pUniformGeodesic`. -/
theorem dist_pUniformGeodesic_target (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (pUniformGeodesic x y t) y = (1 - t) * dist x y :=
  (isGeodesicSegment_pUniformGeodesic x y).dist_apply_target ht

/-- Continuity of `Metric.pUniformGeodesic x y` in the time parameter $t \in \mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_pUniformGeodesic_apply (x y : X) : Continuous (pUniformGeodesic x y) := by
  have hcont : ContinuousOn (pUniformGeodesic x y) (Icc 0 1) :=
    (isGeodesicSegment_pUniformGeodesic x y).continuousOn
  have heq :
      pUniformGeodesic x y =
        fun t ↦ pUniformGeodesic x y (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) := by
    ext t
    simp only [pUniformGeodesic_def,
      projIcc_of_mem zero_le_one (projIcc (0 : ℝ) 1 zero_le_one t).property]
  rw [heq]
  exact hcont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t ↦ (projIcc (0 : ℝ) 1 zero_le_one t).property

end GeodesicBicombing

/-- The canonical geodesic bicombing `[x, x]` is constant with value $x$ in any geodesic metric
space. -/
@[simp, grind =]
theorem pUniformGeodesic_self {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    (x : X) (t : ℝ) : pUniformGeodesic x x t = x := by
  have hu : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    (projIcc (0 : ℝ) 1 zero_le_one t).property
  have hd : dist x (pUniformGeodesic x x t) = 0 := by
    have h := (isGeodesicSegment_pUniformGeodesic x x).dist_source_apply hu
    have heq :
        pUniformGeodesic x x t = pUniformGeodesic x x (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) := by
      simp only [pUniformGeodesic_def, projIcc_of_mem zero_le_one hu]
    rw [heq, h, dist_self, mul_zero]
  exact (dist_eq_zero.1 hd).symm

section PUniformMetric

/-- Every pair of points in a $p$-uniformly convex metric space has at most one metric midpoint. -/
theorem IsPUniformlyConvexSpace.isMetricMidpoint_subsingleton {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] (x y : X) :
    {m : X | IsMetricMidpoint x m y}.Subsingleton :=
  isMetricMidpoint_subsingleton_of_exists
    (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
    (IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X))
    (fun a b ↦ ⟨pUniformGeodesic a b, isGeodesicSegment_pUniformGeodesic a b,
      fun z t ht ↦ IsPUniformlyConvexSpace.dist_rpow_le (p := p) (c := c) (z := z)
        (isGeodesicSegment_pUniformGeodesic a b) t ht⟩) x y

/-- In a $p$-uniformly convex metric space, any two constant-speed minimizing geodesic segments
with the same endpoints agree on $[0, 1]$. -/
theorem IsPUniformlyConvexSpace.eqOn_of_isGeodesicSegment {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {γ₁ γ₂ : ℝ → X} {x y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) :=
  eqOn_of_isMetricMidpoint_subsingleton
    (fun u v ↦ IsPUniformlyConvexSpace.isMetricMidpoint_subsingleton (p := p) (c := c) u v)
    hγ₁ hγ₂

/-- Every constant-speed minimizing geodesic segment from $x$ to $y$ in a $p$-uniformly convex
metric space equals `Metric.pUniformGeodesic x y` on $[0, 1]$. -/
theorem _root_.TauCeti.IsGeodesicSegment.eq_pUniformGeodesic {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = pUniformGeodesic x y t :=
  IsPUniformlyConvexSpace.eqOn_of_isGeodesicSegment (p := p) (c := c)
    hγ (isGeodesicSegment_pUniformGeodesic x y) ht

/-- Endpoint-reversal symmetry of the canonical geodesic bicombing for $t \in [0, 1]$:
`pUniformGeodesic x y (1 - t) = pUniformGeodesic y x t`. -/
theorem pUniformGeodesic_symm {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {x y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pUniformGeodesic x y (1 - t) = pUniformGeodesic y x t :=
  (isGeodesicSegment_pUniformGeodesic x y).reverse.eq_pUniformGeodesic (p := p) (c := c) ht

/-- The $p$-uniform convexity inequality specialized to `Metric.pUniformGeodesic`. -/
theorem dist_pUniformGeodesic_rpow_le {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] (x y z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (pUniformGeodesic x y t) ^ p ≤
      (1 - t) * dist z x ^ p + t * dist z y ^ p - (c / 2) * t * (1 - t) * dist x y ^ p :=
  IsPUniformlyConvexSpace.dist_rpow_le (isGeodesicSegment_pUniformGeodesic x y) t ht

/-- Joint continuity of the clamped geodesic bicombing $(x, y, t) \mapsto [x, y](t)$ on
$X \times X \times \mathbb{R}$ in any $p$-uniformly convex metric space. -/
theorem continuous_pUniformGeodesic {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] :
    Continuous (fun q : X × X × ℝ ↦ pUniformGeodesic q.1 q.2.1 q.2.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x, y, t⟩ ε hε
  set D := dist x y
  have hD : 0 ≤ D := dist_nonneg
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set η : ℝ := (c / 8) * (ε / 2) ^ p with hη_def
  have hη : 0 < η := mul_pos (div_pos hc (by norm_num)) (Real.rpow_pos_of_pos (half_pos hε) p)
  have huc : UniformContinuousOn (fun r : ℝ ↦ r ^ p) (Icc 0 (D + 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const hp0.le).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := huc (2 * η) (by positivity)
  set δ : ℝ := min 1 (min (δ₀ / 4) (ε / (2 * (D + 3))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (div_pos hε (by positivity)))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x', y', s⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hxx', hyy', hts⟩ := hdist
  dsimp only at hxx' hyy' hts ⊢
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  set v : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).property
  have hv : v ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one s).property
  have huv : |u - v| ≤ |s - t| := by
    simp only [u, v, coe_projIcc]
    rw [max_comm 0 (min 1 t), max_comm 0 (min 1 s), min_comm 1 t, min_comm 1 s]
    refine (abs_max_sub_max_le_abs (min t 1) (min s 1) 0).trans ?_
    cases le_total t 1 <;> cases le_total s 1 <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;>
      linarith [abs_nonneg (s - t), le_abs_self (s - t), neg_le_abs (s - t)]
  have hgeod (a b : X) (r : ℝ) :
      pUniformGeodesic a b r = pUniformGeodesic a b (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) := by
    simp only [pUniformGeodesic_def, projIcc_of_mem zero_le_one (projIcc
        (0 : ℝ) 1 zero_le_one r).property]
  rw [hgeod x' y' s, hgeod x y t, dist_comm]
  have hxx'_lt : dist x x' < δ := by rwa [dist_comm] at hxx'
  have hyy'_lt : dist y y' < δ := by rwa [dist_comm] at hyy'
  have hst_lt : |s - t| < δ := by rwa [Real.dist_eq] at hts
  have hx'y' : dist x' y' ≤ D + 2 * δ := by
    have ht1 := dist_triangle4 x' x y y'
    rw [dist_comm x' x] at ht1
    linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h3δ_lt : 3 * δ < δ₀ := by
    have h := (min_le_right 1 (min (δ₀ / 4) (ε / (2 * (D + 3))))).trans (min_le_left _ _)
    linarith
  set γu := pUniformGeodesic x y u
  set σu := pUniformGeodesic x' y' u
  set m := pUniformGeodesic γu σu (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstep {z : X} {α : ℝ} (hα0 : 0 ≤ α) (hαD : α ≤ D)
      (hzγ : dist z γu = α) (hzσ : dist z σu ≤ α + 3 * δ) :
      dist z m ^ p < α ^ p + η - (c / 8) * dist γu σu ^ p := by
    have h1 := dist_pUniformGeodesic_rpow_le (p := p) (c := c) γu σu z hhalf
    have hα_mem : α ∈ Icc 0 (D + 3) := ⟨hα0, by linarith⟩
    have hβ_mem : α + 3 * δ ∈ Icc 0 (D + 3) := ⟨by linarith, by linarith⟩
    have hdist_ab : dist (α + 3 * δ) α < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact h3δ_lt
    have hdiff : (α + 3 * δ) ^ p - α ^ p < 2 * η := by
      have h := hδ₀_prop _ hβ_mem _ hα_mem hdist_ab
      rw [Real.dist_eq] at h
      exact (le_abs_self _).trans_lt h
    have hzσp : dist z σu ^ p ≤ (α + 3 * δ) ^ p :=
      Real.rpow_le_rpow dist_nonneg hzσ hp0.le
    rw [hzγ] at h1
    have h1' :
        dist z m ^ p ≤
          (1 / 2 : ℝ) * α ^ p + (1 / 2 : ℝ) * (α + 3 * δ) ^ p - (c / 8) * dist γu σu ^ p := by
      have hc8 :
          (c / 2) * (1 / 2) * (1 - 1 / 2) * dist γu σu ^ p = (c / 8) * dist γu σu ^ p := by
        ring
      linarith
    linarith
  have hxγ : dist x γu = u * D := (isGeodesicSegment_pUniformGeodesic x y).dist_source_apply hu
  have hyγ : dist y γu = (1 - u) * D := by
    rw [dist_comm]
    exact (isGeodesicSegment_pUniformGeodesic x y).dist_apply_target hu
  have hxσ : dist x σu ≤ u * D + 3 * δ := by
    have htri := dist_triangle x x' σu
    have hx'σ : dist x' σu = u * dist x' y' :=
      (isGeodesicSegment_pUniformGeodesic x' y').dist_source_apply hu
    have hu2 : u * (2 * δ) ≤ 2 * δ := by nlinarith [hu.2, hδ.le]
    nlinarith [hu.1, hx'y']
  have hyσ : dist y σu ≤ (1 - u) * D + 3 * δ := by
    have htri := dist_triangle y y' σu
    have hy'σ : dist y' σu = (1 - u) * dist x' y' := by
      rw [dist_comm]
      exact (isGeodesicSegment_pUniformGeodesic x' y').dist_apply_target hu
    have h1u2 : (1 - u) * (2 * δ) ≤ 2 * δ := by nlinarith [hu.1, hδ.le]
    nlinarith [sub_nonneg.2 hu.2, hx'y']
  have hxm := hstep (mul_nonneg hu.1 hD) (by nlinarith [hu.2, hD]) hxγ hxσ
  have hym := hstep (mul_nonneg (sub_nonneg.2 hu.2) hD) (by nlinarith [hu.1, hD]) hyγ hyσ
  have htri_xy : D ≤ dist x m + dist y m := by
    simpa only [dist_comm y m] using dist_triangle x m y
  have hc8_lt : (c / 8) * dist γu σu ^ p < η := by
    rcases le_or_gt (u * D) (dist x m) with hux | hux
    · have hp_le : (u * D) ^ p ≤ dist x m ^ p :=
        Real.rpow_le_rpow (mul_nonneg hu.1 hD) hux hp0.le
      linarith
    · have huv_le : (1 - u) * D ≤ dist y m := by linarith
      have hp_le : ((1 - u) * D) ^ p ≤ dist y m ^ p :=
        Real.rpow_le_rpow (mul_nonneg (sub_nonneg.2 hu.2) hD) huv_le hp0.le
      linarith
  have hrpow_lt : dist γu σu ^ p < (ε / 2) ^ p := by
    have hc8 : 0 < c / 8 := by positivity
    rw [hη_def] at hc8_lt
    exact (mul_lt_mul_iff_right₀ hc8).1 hc8_lt
  have hdist1 : dist γu σu < ε / 2 :=
    (Real.rpow_lt_rpow_iff dist_nonneg (half_pos hε).le hp0).1 hrpow_lt
  have hdist2 : dist σu (pUniformGeodesic x' y' v) ≤ ε / 2 := by
    have heq2 :
        dist σu (pUniformGeodesic x' y' v) = |u - v| * dist x' y' :=
      (isGeodesicSegment_pUniformGeodesic x' y').dist_eq u hu v hv
    have hδ_bound : δ ≤ ε / (2 * (D + 3)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hδ_mul : δ * (D + 3) ≤ ε / 2 := by
      calc δ * (D + 3) ≤ (ε / (2 * (D + 3))) * (D + 3) :=
            mul_le_mul_of_nonneg_right hδ_bound (by positivity)
        _ = ε / 2 := by field_simp
    calc dist σu (pUniformGeodesic x' y' v) = |u - v| * dist x' y' := heq2
      _ ≤ δ * (D + 2 * δ) := mul_le_mul (huv.trans hst_lt.le) hx'y' dist_nonneg hδ.le
      _ ≤ δ * (D + 3) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ ≤ ε / 2 := hδ_mul
  have htri_tot := dist_triangle γu σu (pUniformGeodesic x' y' v)
  linarith

end PUniformMetric

/-! ### Geodesic Convexity of Closed Balls and Concrete Models -/

/-- Every closed ball in a $p$-uniformly convex pseudometric space is geodesically convex. -/
theorem isGeodesicallyConvex_closedBall_of_isPUniformlyConvex {p c : ℝ} {X : Type*}
    [PseudoMetricSpace X] [IsPUniformlyConvexSpace p c X] (z : X) (r : ℝ) :
    IsGeodesicallyConvex (closedBall z r) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_closedBall'] at hx hy ⊢
  have hr : 0 ≤ r := dist_nonneg.trans hx
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc0 : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hcmp := IsPUniformlyConvexSpace.dist_rpow_le (p := p) (c := c) (z := z) hγ t ht
  have hx_pow : dist z x ^ p ≤ r ^ p := Real.rpow_le_rpow dist_nonneg hx hp0.le
  have hy_pow : dist z y ^ p ≤ r ^ p := Real.rpow_le_rpow dist_nonneg hy hp0.le
  have hpenalty : 0 ≤ (c / 2) * t * (1 - t) * dist x y ^ p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ht.1) h1t) (Real.rpow_nonneg dist_nonneg p)
  have hpow : dist z (γ t) ^ p ≤ r ^ p := by
    have ht0 : 0 ≤ t := ht.1
    calc dist z (γ t) ^ p
        ≤ (1 - t) * dist z x ^ p + t * dist z y ^ p -
            (c / 2) * t * (1 - t) * dist x y ^ p := hcmp
      _ ≤ (1 - t) * dist z x ^ p + t * dist z y ^ p := sub_le_self _ hpenalty
      _ ≤ (1 - t) * r ^ p + t * r ^ p := by gcongr
      _ = r ^ p := by ring
  exact (Real.rpow_le_rpow_iff dist_nonneg hr hp0).1 hpow

/-- Every $\mathrm{CAT}(0)$ pseudometric space is $2$-uniformly convex with constant $c = 2$. -/
theorem _root_.TauCeti.IsCATZeroSpace.toIsPUniformlyConvexSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] : IsPUniformlyConvexSpace 2 2 X where
  toIsGeodesicSpace := inferInstance
  one_lt_p := by norm_num
  c_pos := by norm_num
  dist_rpow_le {x y z γ} hγ t ht := by
    simpa only [Real.rpow_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
      hγ.dist_sq_le z ht

/-- Every real inner product space is $2$-uniformly convex with constant $c = 2$. -/
theorem isPUniformlyConvexSpace_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsPUniformlyConvexSpace 2 2 E :=
  TauCeti.IsCATZeroSpace.toIsPUniformlyConvexSpace

/-- The real line $\mathbb{R}$ is a $4$-uniformly convex metric space with constant $c = 1 / 2$. -/
theorem isPUniformlyConvexSpace_real_four : IsPUniformlyConvexSpace 4 (1 / 2) ℝ where
  toIsGeodesicSpace := inferInstance
  one_lt_p := by norm_num
  c_pos := by norm_num
  dist_rpow_le {x y z γ} hγ t ht := by
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring', Real.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq, abs_rpow_four, abs_rpow_four, abs_rpow_four, abs_rpow_four]
    have heq1 : z - (t * (y - x) + x) = (1 - t) * (z - x) + t * (z - y) := by ring
    have heq2 : x - y = (z - y) - (z - x) := by ring
    have hpow : (x - y) ^ 4 = ((z - x) - (z - y)) ^ 4 := by rw [heq2]; ring
    rw [heq1, hpow]
    have hineq := real_four_rpow_ineq (z - x) (z - y) t ht
    linarith

/-- The two-dimensional $\ell_4$ plane `PiLp 4 (fun _ : Fin 2 ↦ ℝ)` is a $4$-uniformly convex
metric space with constant $c = 1 / 2$. -/
theorem isPUniformlyConvexSpace_piLp_four :
    IsPUniformlyConvexSpace 4 (1 / 2) (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) := by
  have _ : StrictConvexSpace ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) := strictConvexSpace_piLp_four
  refine
    { toIsGeodesicSpace := inferInstance
      one_lt_p := by norm_num
      c_pos := by norm_num
      dist_rpow_le := fun {x y z γ} hγ t ht ↦ ?_ }
  have h4_pos : (0 : ℝ) < (4 : ℝ≥0∞).toReal := by norm_num
  have hdist4 (u v : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
      dist u v ^ (4 : ℝ) = (u 0 - v 0) ^ 4 + (u 1 - v 1) ^ 4 := by
    have hsum : dist u v ^ (4 : ℝ) = ∑ i : Fin 2, dist (u i) (v i) ^ (4 : ℝ) := by
      rw [PiLp.dist_eq_sum h4_pos, ENNReal.toReal_ofNat, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) (by norm_num)]
    rw [hsum, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, abs_rpow_four, abs_rpow_four]
  rw [hγ.eq_lineMap ht, hdist4, hdist4, hdist4, hdist4]
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have heq0 : z 0 - ((1 - t) * x 0 + t * y 0) = (1 - t) * (z 0 - x 0) + t * (z 0 - y 0) := by
    ring
  have heq1 : z 1 - ((1 - t) * x 1 + t * y 1) = (1 - t) * (z 1 - x 1) + t * (z 1 - y 1) := by
    ring
  have hp0 : (x 0 - y 0) ^ 4 = ((z 0 - x 0) - (z 0 - y 0)) ^ 4 := by ring
  have hp1 : (x 1 - y 1) ^ 4 = ((z 1 - x 1) - (z 1 - y 1)) ^ 4 := by ring
  rw [heq0, heq1, hp0, hp1]
  have h0 := real_four_rpow_ineq (z 0 - x 0) (z 0 - y 0) t ht
  have h1 := real_four_rpow_ineq (z 1 - x 1) (z 1 - y 1) t ht
  linarith

/-- The two-dimensional $\ell_1$ plane `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is not $p$-uniformly convex
for any $p, c \in \mathbb{R}$, witnessed by the two distinct midpoints $(1, 0)$ and $(0, 1)$ of
$(0, 0)$ and $(1, 1)$. -/
theorem not_isPUniformlyConvexSpace_piLp_one :
    ∀ p c : ℝ, ¬ IsPUniformlyConvexSpace p c (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  intro p c h
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := 0
  let y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 0 1 + PiLp.single 1 1 1
  let m₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 0 1
  let m₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 1 1
  have hdist (u v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
      dist u v = |u 0 - v 0| + |u 1 - v 1| := by
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have hm₁ : IsMetricMidpoint x m₁ y := by
    rw [isMetricMidpoint_iff, hdist, hdist, hdist]
    simp [x, y, m₁]
  have hm₂ : IsMetricMidpoint x m₂ y := by
    rw [isMetricMidpoint_iff, hdist, hdist, hdist]
    simp [x, y, m₂]
  have heq : m₁ = m₂ := h.isMetricMidpoint_subsingleton x y hm₁ hm₂
  have h0 := congr_arg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) heq
  simp [m₁, m₂] at h0

end

end Metric
