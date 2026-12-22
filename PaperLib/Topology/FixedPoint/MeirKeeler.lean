module

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.FixedPoint.Edelstein

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Meir–Keeler Contractions and Meir–Keeler's Fixed-Point Theorem

Meir–Keeler (1969) weakly uniformly strict contractions on pseudometric and metric spaces, their
nonexpansiveness, continuity, Edelstein contractivity, and fixed-point uniqueness, the reduction of
Meir–Keeler contractions on finite metric spaces to Banach contractions, Meir–Keeler's fixed-point
and global Picard convergence theorem on nonempty complete metric spaces, and concrete separating
and sharpness witnesses.

## Main declarations

- `IsMeirKeelerContraction`, `isMeirKeelerContraction_def`, `isMeirKeelerContraction_iff`,
  `IsMeirKeelerContraction.dist_lt_of_pos`, `IsMeirKeelerContraction.dist_lt_of_ne`,
  `IsMeirKeelerContraction.dist_le`, `IsMeirKeelerContraction.isEdelsteinContractive`,
  `IsMeirKeelerContraction.lipschitzWith_one`, `IsMeirKeelerContraction.uniformContinuous`,
  `IsMeirKeelerContraction.continuous`, `ContractingWith.isMeirKeelerContraction`,
  `IsMeirKeelerContraction.eq_of_isFixedPt`, `IsMeirKeelerContraction.subsingleton_fixedPoints`:
  Meir–Keeler contraction predicate, basic metric/topological API, Banach bridge, and fixed-point
  uniqueness.
- `IsMeirKeelerContraction.tendsto_step_dist_zero`, `IsMeirKeelerContraction.cauchySeq_iterate`,
  `IsMeirKeelerContraction.tendsto_iterate_of_isFixedPt`,
  `IsMeirKeelerContraction.existsUnique_fixedPt`, `IsMeirKeelerContraction.fixedPoint`,
  `IsMeirKeelerContraction.fixedPoint_def`, `IsMeirKeelerContraction.isFixedPt_fixedPoint`,
  `IsMeirKeelerContraction.eq_fixedPoint_of_isFixedPt`,
  `IsMeirKeelerContraction.fixedPoints_eq_singleton`, `IsMeirKeelerContraction.tendsto_iterate`:
  Meir–Keeler's (1969) fixed-point theorem and global Picard convergence.
- `IsMeirKeelerContraction.exists_dist_le_mul_of_finite`,
  `IsMeirKeelerContraction.exists_contractingWith_of_finite`: finite metric space reduction to
  Banach contractions.
- `isMeirKeelerContraction_absDivMap`, `not_contractingWith_absDivMap`,
  `not_isMeirKeelerContraction_edelsteinNoFixedPtMap`, `not_isMeirKeelerContraction_id`,
  `halfIocMap`, `isMeirKeelerContraction_halfIocMap`,
  `exists_nontrivial_incomplete_isMeirKeelerContraction_fixedPt_free`: nonlinear non-Banach
  witness `absDivMap`, strict separation from `IsEdelsteinContractive`, negative identity witness,
  and incomplete-space fixed-point-free witness on `Set.Ioc (0 : ℝ) 1`.

## References

* Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 6*, arXiv:2212.09960
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section MeirKeelerContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Meir–Keeler contraction* (weakly
uniformly strict contraction) if for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\varepsilon \le d(x, y) < \varepsilon + \delta$ implies $d(Tx, Ty) < \varepsilon$. -/
def IsMeirKeelerContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ dist x y → dist x y < ε + δ → dist (T x) (T y) < ε

/-- Explicit unfolding identity for `IsMeirKeelerContraction`. -/
lemma isMeirKeelerContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsMeirKeelerContraction T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ dist x y → dist x y < ε + δ → dist (T x) (T y) < ε) :=
  rfl

/-- Unfolding characterization of `IsMeirKeelerContraction T`. -/
@[simp, grind =]
lemma isMeirKeelerContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsMeirKeelerContraction T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ dist x y → dist x y < ε + δ → dist (T x) (T y) < ε :=
  Iff.rfl

/-- Every Banach `ContractingWith` self-map on a metric space is a Meir–Keeler contraction. -/
theorem _root_.ContractingWith.isMeirKeelerContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsMeirKeelerContraction T := by
  intro ε hε
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hT.1
  refine ⟨(1 - (K : ℝ)) * ε, mul_pos (sub_pos.mpr hK1) hε, fun x y _ hlt ↦ ?_⟩
  have hle : dist (T x) (T y) ≤ (K : ℝ) * dist x y := hT.dist_le_mul x y
  have hmul : (K : ℝ) * dist x y ≤ (K : ℝ) * (ε + (1 - (K : ℝ)) * ε) :=
    mul_le_mul_of_nonneg_left hlt.le K.coe_nonneg
  have hgap : (K : ℝ) * (ε + (1 - (K : ℝ)) * ε) < ε := by nlinarith
  exact (hle.trans hmul).trans_lt hgap

namespace IsMeirKeelerContraction

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Strict distance contraction $d(Tx, Ty) < d(x, y)$ whenever $0 < d(x, y)$. -/
theorem dist_lt_of_pos (hT : IsMeirKeelerContraction T) {x y : X} (hxy : 0 < dist x y) :
    dist (T x) (T y) < dist x y := by
  obtain ⟨δ, hδ, h⟩ := hT (dist x y) hxy
  exact h x y le_rfl (lt_add_of_pos_right _ hδ)

private lemma step_dist_eq_zero_succ (hT : IsMeirKeelerContraction T) {u : X}
    (hu : dist u (T u) = 0) : dist (T u) (T (T u)) = 0 := by
  by_contra hne
  let r : ℝ := dist (T u) (T (T u))
  have hr : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  let y : ℕ → X := fun k ↦ T^[k] u
  let b : ℕ → ℝ := fun k ↦ dist (y 1) (y k)
  have hy0 : y 0 = u := rfl
  have hy1 : y 1 = T u := rfl
  have hy2 : y 2 = T (T u) := rfl
  have hdist0 : ∀ k, dist (y 0) (y k) = b k := fun k ↦ by
    have h1 := dist_triangle (y 0) (y 1) (y k)
    have h2 := dist_triangle (y 1) (y 0) (y k)
    rw [hy0, hy1, hu] at h1
    rw [dist_comm (y 1) (y 0), hy0, hy1, hu] at h2
    dsimp only [b]
    rw [hy0, hy1]
    exact le_antisymm (by linarith) (by linarith)
  have hind : ∀ n : ℕ, 0 < b (n + 2) ∧ b (n + 2) ≤ r := fun n ↦ by
    induction n with
    | zero => exact ⟨hr, le_rfl⟩
    | succ m ih =>
      have hlt_prev : b (m + 3) < b (m + 2) := by
        have hpos : 0 < dist (y 0) (y (m + 2)) := by rw [hdist0]; exact ih.1
        have hy1' : T (y 0) = y 1 := rfl
        have hy3' : T (y (m + 2)) = y (m + 3) := (iterate_succ_apply' T (m + 2) u).symm
        calc b (m + 3) = dist (T (y 0)) (T (y (m + 2))) := by rw [hy1', hy3']
          _ < dist (y 0) (y (m + 2)) := hT.dist_lt_of_pos hpos
          _ = b (m + 2) := hdist0 (m + 2)
      have hpos_next : 0 < b (m + 3) := by
        by_contra hle
        have hb0 : dist (y 1) (y (m + 3)) = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
        have htri1 := dist_triangle (y 2) (y (m + 3)) (y 1)
        have htri2 := dist_triangle (y 2) (y 1) (y (m + 3))
        rw [dist_comm (y (m + 3)) (y 1), hb0, add_zero] at htri1
        rw [hb0, add_zero] at htri2
        have heq : dist (y 2) (y (m + 3)) = r := by
          have hr' : dist (y 2) (y 1) = r := by rw [hy2, hy1, dist_comm]
          exact le_antisymm (htri2.trans_eq hr') (hr'.symm.trans_le htri1)
        have hlt_r : dist (y 2) (y (m + 3)) < r := by
          have hcontr : dist (T (y 1)) (T (y (m + 2))) < dist (y 1) (y (m + 2)) :=
            hT.dist_lt_of_pos ih.1
          have hy2' : T (y 1) = y 2 := rfl
          have hy3' : T (y (m + 2)) = y (m + 3) := (iterate_succ_apply' T (m + 2) u).symm
          rw [hy2', hy3'] at hcontr
          exact hcontr.trans_le ih.2
        linarith
      exact ⟨hpos_next, hlt_prev.le.trans ih.2⟩
  let c : ℕ → ℝ := fun n ↦ b (n + 2)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ (hind n).1
  have hc_anti : StrictAnti c := strictAnti_nat_of_succ_lt fun n ↦ by
    have hpos : 0 < dist (y 0) (y (n + 2)) := by rw [hdist0]; exact hc_pos n
    have hy1' : T (y 0) = y 1 := rfl
    have hy3' : T (y (n + 2)) = y (n + 3) := (iterate_succ_apply' T (n + 2) u).symm
    calc c (n + 1) = dist (T (y 0)) (T (y (n + 2))) := by rw [hy1', hy3']
      _ < dist (y 0) (y (n + 2)) := hT.dist_lt_of_pos hpos
      _ = c n := hdist0 (n + 2)
  have hc_bdd : BddBelow (range c) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hc_pos n).le⟩
  have hc_lim : Tendsto c atTop (𝓝 (⨅ n, c n)) := tendsto_atTop_ciInf hc_anti.antitone hc_bdd
  have hinf_zero : (⨅ n, c n) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun n ↦ (hc_pos n).le)
    by_contra hnot
    have hL : 0 < ⨅ n, c n := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hMK⟩ := hT (⨅ n, c n) hL
    obtain ⟨n, hn⟩ :=
      eventually_atTop.mp (hc_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ)))
    have hge : ⨅ m, c m ≤ dist (y 0) (y (n + 2)) := by rw [hdist0]; exact ciInf_le hc_bdd n
    have hlt : dist (y 0) (y (n + 2)) < (⨅ m, c m) + δ := by rw [hdist0]; exact hn n le_rfl
    have hcontr : c (n + 1) < ⨅ m, c m := by
      have hy1' : T (y 0) = y 1 := rfl
      have hy3' : T (y (n + 2)) = y (n + 3) := (iterate_succ_apply' T (n + 2) u).symm
      calc c (n + 1) = dist (T (y 0)) (T (y (n + 2))) := by rw [hy1', hy3']
        _ < ⨅ m, c m := hMK (y 0) (y (n + 2)) hge hlt
    exact not_lt_of_ge (ciInf_le hc_bdd (n + 1)) hcontr
  rw [hinf_zero] at hc_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_lim (r / 2) (half_pos hr)
  have hcN : c N < r / 2 := by
    simpa [Real.dist_eq, abs_of_pos (hc_pos N)] using hN N le_rfl
  have hcN1 : c (N + 1) < r / 2 := by
    simpa [Real.dist_eq, abs_of_pos (hc_pos (N + 1))] using hN (N + 1) (Nat.le_succ N)
  have hstep : dist (y 2) (y (N + 3)) < c N := by
    have hlt := hT.dist_lt_of_pos (hc_pos N)
    simpa only [c, b, y, iterate_succ_apply'] using hlt
  have htri := dist_triangle (y 2) (y (N + 3)) (y 1)
  have h21 : dist (y 2) (y 1) = r := by rw [hy2, hy1, dist_comm]
  have h31 : dist (y (N + 3)) (y 1) = c (N + 1) := dist_comm _ _
  linarith

/-- Consecutive Picard iterate displacements $d(T^{[n]}(x_0), T^{[n+1]}(x_0))$ converge to $0$
for every Meir–Keeler contraction on a pseudometric space. -/
theorem tendsto_step_dist_zero (hT : IsMeirKeelerContraction T) (x₀ : X) :
    Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ a n) with h0 | hpos
    · have h0' : dist (T^[n] x₀) (T (T^[n] x₀)) = 0 := by
        simpa only [a, iterate_succ_apply'] using h0.symm
      have hsucc : dist (T (T^[n] x₀)) (T (T (T^[n] x₀))) = 0 :=
        hT.step_dist_eq_zero_succ h0'
      have h1 : a (n + 1) = 0 := by simpa only [a, iterate_succ_apply'] using hsucc
      linarith
    · simpa only [a, iterate_succ_apply'] using (hT.dist_lt_of_pos hpos).le
  have ha_bdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hinf_zero : (⨅ n, a n) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun _ ↦ dist_nonneg)
    by_contra hnot
    have hL : 0 < ⨅ n, a n := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hMK⟩ := hT (⨅ n, a n) hL
    obtain ⟨n, hn⟩ :=
      eventually_atTop.mp (ha_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ)))
    have hcontr : a (n + 1) < ⨅ m, a m := by
      simpa only [a, iterate_succ_apply'] using
        hMK (T^[n] x₀) (T^[n + 1] x₀) (ciInf_le ha_bdd n) (hn n le_rfl)
    exact not_lt_of_ge (ciInf_le ha_bdd (n + 1)) hcontr
  rwa [hinf_zero] at ha_lim

/-- Every Picard orbit of a Meir–Keeler contraction on a pseudometric space is a Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsMeirKeelerContraction T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  rw [Metric.cauchySeq_iff]
  intro η hη
  let r : ℝ := η / 4
  have hr : 0 < r := by positivity
  obtain ⟨δ₀, hδ₀, hMK⟩ := hT r hr
  let δ : ℝ := min δ₀ r
  have hδ_pos : 0 < δ := lt_min hδ₀ hr
  have hδ_le_r : δ ≤ r := min_le_right _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hT.tendsto_step_dist_zero x₀) (δ / 3) (by positivity)
  have hstep_lt : ∀ n ≥ N, dist (T^[n] x₀) (T^[n + 1] x₀) < δ / 3 := fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn
  have hbound : ∀ k n : ℕ, N ≤ n → dist (T^[n] x₀) (T^[n + k] x₀) < r + 2 * δ / 3 := by
    intro k
    induction k with
    | zero =>
      intro n _
      simp only [Nat.add_zero, dist_self]
      linarith
    | succ k ih =>
      intro n hn
      rcases lt_or_ge (dist (T^[n] x₀) (T^[n + k] x₀)) (r + δ / 3) with hlt | hge
      · have h1 := dist_triangle (T^[n] x₀) (T^[n + k] x₀) (T^[n + (k + 1)] x₀)
        have h2 : dist (T^[n + k] x₀) (T^[n + (k + 1)] x₀) < δ / 3 := by
          rw [← Nat.add_assoc]
          exact hstep_lt (n + k) (le_trans hn (Nat.le_add_right n k))
        linarith
      · have hih := ih n hn
        have hr_le : r ≤ dist (T^[n] x₀) (T^[n + k] x₀) := by linarith
        have hr_lt : dist (T^[n] x₀) (T^[n + k] x₀) < r + δ₀ := by linarith
        have hcontr : dist (T^[n + 1] x₀) (T^[n + (k + 1)] x₀) < r := by
          have heq1 : T^[n + 1] x₀ = T (T^[n] x₀) := iterate_succ_apply' T n x₀
          have heq2 : T^[n + (k + 1)] x₀ = T (T^[n + k] x₀) := by
            rw [← Nat.add_assoc, iterate_succ_apply']
          rw [heq1, heq2]
          exact hMK _ _ hr_le hr_lt
        have h1 := dist_triangle (T^[n] x₀) (T^[n + 1] x₀) (T^[n + (k + 1)] x₀)
        have h2 := hstep_lt n hn
        linarith
  have hlt_eta : r + 2 * δ / 3 < η := by
    have hr_eq : r = η / 4 := rfl
    linarith
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · have hle := hbound (n - m) m hm
    rw [Nat.add_sub_of_le hmn] at hle
    exact hle.trans hlt_eta
  · have hle := hbound (m - n) n hn
    rw [Nat.add_sub_of_le hnm, dist_comm] at hle
    exact hle.trans hlt_eta

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Strict distance contraction $d(Tx, Ty) < d(x, y)$ for distinct points $x \ne y$ in a metric
space. -/
theorem dist_lt_of_ne (hT : IsMeirKeelerContraction T) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y :=
  hT.dist_lt_of_pos (dist_pos.mpr hxy)

/-- Nonexpansiveness $d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$ in a metric space. -/
theorem dist_le (hT : IsMeirKeelerContraction T) (x y : X) :
    dist (T x) (T y) ≤ dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hT.dist_lt_of_ne hxy).le

/-- Every Meir–Keeler contraction on a metric space is Edelstein contractive. -/
theorem isEdelsteinContractive (hT : IsMeirKeelerContraction T) : IsEdelsteinContractive T :=
  fun _ _ hxy ↦ hT.dist_lt_of_ne hxy

/-- Every Meir–Keeler contraction on a metric space is $1$-Lipschitz. -/
theorem lipschitzWith_one (hT : IsMeirKeelerContraction T) : LipschitzWith 1 T :=
  hT.isEdelsteinContractive.lipschitzWith_one

/-- Every Meir–Keeler contraction on a metric space is uniformly continuous. -/
theorem uniformContinuous (hT : IsMeirKeelerContraction T) : UniformContinuous T :=
  hT.lipschitzWith_one.uniformContinuous

/-- Every Meir–Keeler contraction on a metric space is continuous. -/
theorem continuous (hT : IsMeirKeelerContraction T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- A Meir–Keeler contraction on a metric space has at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsMeirKeelerContraction T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y :=
  hT.isEdelsteinContractive.eq_of_isFixedPt hx hy

/-- The fixed-point set of a Meir–Keeler contraction on a metric space is a subsingleton. -/
theorem subsingleton_fixedPoints (hT : IsMeirKeelerContraction T) : (fixedPoints T).Subsingleton :=
  hT.isEdelsteinContractive.subsingleton_fixedPoints

/-- Every Picard orbit of a Meir–Keeler contraction on a metric space converges to any fixed point
of $T$. -/
theorem tendsto_iterate_of_isFixedPt (hT : IsMeirKeelerContraction T) {p : X}
    (hp : IsFixedPt T p) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let b : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) p
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n ↦ by
    calc b (n + 1) = dist (T (T^[n] x₀)) (T p) := by simp only [b, iterate_succ_apply', hp.eq]
      _ ≤ dist (T^[n] x₀) p := hT.dist_le (T^[n] x₀) p
  have hb_bdd : BddBelow (range b) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have hb_lim : Tendsto b atTop (𝓝 (⨅ n, b n)) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hinf_zero : (⨅ n, b n) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun _ ↦ dist_nonneg)
    by_contra hnot
    have hL : 0 < ⨅ n, b n := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hMK⟩ := hT (⨅ n, b n) hL
    obtain ⟨n, hn⟩ :=
      eventually_atTop.mp (hb_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ)))
    have hcontr : b (n + 1) < ⨅ m, b m := by
      calc b (n + 1) = dist (T (T^[n] x₀)) (T p) := by simp only [b, iterate_succ_apply', hp.eq]
        _ < ⨅ m, b m := hMK (T^[n] x₀) p (ciInf_le hb_bdd n) (hn n le_rfl)
    exact not_lt_of_ge (ciInf_le hb_bdd (n + 1)) hcontr
  rwa [hinf_zero] at hb_lim

/-- **Finite Metric Space Reduction**: on a finite metric space, every Meir–Keeler contraction
satisfies a global Lipschitz contraction bound $d(Tx, Ty) \le k \, d(x, y)$ with $0 < k < 1$. -/
theorem exists_dist_le_mul_of_finite [Finite X] (hT : IsMeirKeelerContraction T) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ k * dist x y := by
  classical
  by_cases hnt : Nontrivial X
  · have : Fintype X := Fintype.ofFinite X
    let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
    obtain ⟨a, b, hab⟩ := hnt
    have hS : S.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    let M : ℝ := S.sup' hS fun p ↦ dist (T p.1) (T p.2) / dist p.1 p.2
    have hM_lt : M < 1 := (Finset.sup'_lt_iff hS).mpr fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact (div_lt_one (dist_pos.mpr hne)).mpr (hT.dist_lt_of_ne hne)
    refine ⟨max M (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hM_lt (by norm_num),
      fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hdiv : dist (T x) (T y) / dist x y ≤ max M (1 / 2) :=
        (Finset.le_sup' (fun p : X × X ↦ dist (T p.1) (T p.2) / dist p.1 p.2) hmem).trans
          (le_max_left _ _)
      exact (div_le_iff₀ (dist_pos.mpr hxy)).mp hdiv
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y]
    simp

/-- **Finite Metric Space Reduction**: on a finite metric space, every Meir–Keeler contraction is
a Banach `ContractingWith` map for some constant $k \in \mathbb{R}_{\ge 0}$ with $0 < k < 1$. -/
theorem exists_contractingWith_of_finite [Finite X] (hT : IsMeirKeelerContraction T) :
    ∃ k : ℝ≥0, 0 < (k : ℝ) ∧ (k : ℝ) < 1 ∧ ContractingWith k T := by
  obtain ⟨k, hk0, hk1, hle⟩ := hT.exists_dist_le_mul_of_finite
  refine ⟨⟨k, hk0.le⟩, hk0, hk1, ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hle⟩⟩

end Metric

section Complete

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}

/-- **Meir–Keeler's Fixed-Point Theorem (1969)**: every Meir–Keeler contraction on a nonempty
complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (hT : IsMeirKeelerContraction T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x₀)
  exact ⟨p, isFixedPt_of_tendsto_iterate hp hT.continuous.continuousAt,
    fun q hq ↦ hT.eq_of_isFixedPt hq (isFixedPt_of_tendsto_iterate hp hT.continuous.continuousAt)⟩

/-- Distinguished unique fixed point of a Meir–Keeler contraction on a nonempty complete metric
space. -/
noncomputable def fixedPoint (hT : IsMeirKeelerContraction T) : X :=
  hT.existsUnique_fixedPt.choose

/-- Explicit definition of `IsMeirKeelerContraction.fixedPoint`. -/
lemma fixedPoint_def (hT : IsMeirKeelerContraction T) :
    hT.fixedPoint = hT.existsUnique_fixedPt.choose :=
  rfl

/-- `IsMeirKeelerContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsMeirKeelerContraction T) : IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsMeirKeelerContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsMeirKeelerContraction T) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Meir–Keeler contraction on a nonempty complete metric space is the
singleton `{hT.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hT : IsMeirKeelerContraction T) :
    fixedPoints T = {hT.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hy ↦ hT.eq_fixedPoint_of_isFixedPt hy, fun hy ↦ hy.symm ▸ hT.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of a Meir–Keeler contraction on a nonempty complete metric space converges
to `IsMeirKeelerContraction.fixedPoint`. -/
theorem tendsto_iterate (hT : IsMeirKeelerContraction T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 hT.fixedPoint) :=
  hT.tendsto_iterate_of_isFixedPt hT.isFixedPt_fixedPoint x₀

end Complete

end IsMeirKeelerContraction

end MeirKeelerContraction

section MeirKeelerWitnesses

open Set Filter Function
open scoped Topology NNReal

/-- Positive separating witness: $T_1(x) = \lvert x \rvert / (\lvert x \rvert + 1)$ on $\mathbb{R}$
is a Meir–Keeler contraction. -/
theorem isMeirKeelerContraction_absDivMap : IsMeirKeelerContraction absDivMap := by
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x y _ hlt ↦ ?_⟩
  have hle : dist (absDivMap x) (absDivMap y) ≤ dist x y / (dist x y + 1) := dist_absDivMap_le x y
  have hden : 0 < dist x y + 1 := by positivity
  have hmul : dist x y < ε * (dist x y + 1) := by
    rcases lt_or_ge ε 1 with hε1 | hε1
    · have h1 : 0 < 1 - ε := sub_pos.mpr hε1
      have h2 : (1 - ε) * dist x y < (1 - ε) * (ε + ε ^ 2) :=
        mul_lt_mul_of_pos_left hlt h1
      have h3 : (1 - ε) * (ε + ε ^ 2) = ε - ε ^ 3 := by ring
      have h4 : 0 < ε ^ 3 := pow_pos hε 3
      linarith
    · nlinarith [dist_nonneg (x := x) (y := y)]
  exact hle.trans_lt ((div_lt_iff₀ hden).mpr hmul)

/-- `absDivMap` is not a Banach contraction (`ContractingWith`) for any $K \in \mathbb{R}_{\ge 0}$.
-/
theorem not_contractingWith_absDivMap (K : ℝ≥0) : ¬ ContractingWith K absDivMap := fun hK ↦
  not_exists_lt_one_dist_absDivMap_le_mul ⟨K, NNReal.coe_lt_one.mpr hK.1, hK.dist_le_mul⟩

/-- Separating non-vacuity witness: there exists a Meir–Keeler contraction on a `Nontrivial`
complete metric space that is not a Banach contraction for any $K$. -/
theorem exists_nontrivial_isMeirKeelerContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsMeirKeelerContraction X m.toPseudoMetricSpace T ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T :=
  ⟨ℝ, inferInstance, absDivMap, inferInstance, inferInstance, isMeirKeelerContraction_absDivMap,
    not_contractingWith_absDivMap⟩

/-- `edelsteinNoFixedPtMap` on $[0, \infty)$ is not a Meir–Keeler contraction. -/
theorem not_isMeirKeelerContraction_edelsteinNoFixedPtMap :
    ¬ IsMeirKeelerContraction edelsteinNoFixedPtMap := by
  intro h
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  exact not_isFixedPt_edelsteinNoFixedPtMap _ h.isFixedPt_fixedPoint

/-- Separating witness between Edelstein and Meir–Keeler contractions: there exists a
`Nontrivial` complete metric space and an Edelstein contractive self-map that fails to be a
Meir–Keeler contraction. -/
theorem exists_nontrivial_complete_isEdelsteinContractive_not_meirKeeler :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsEdelsteinContractive X m.toPseudoMetricSpace T ∧
        ¬ @IsMeirKeelerContraction X m.toPseudoMetricSpace T := by
  have hnt : Nontrivial (Set.Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  exact ⟨Set.Ici (0 : ℝ), inferInstance, edelsteinNoFixedPtMap, hnt,
    isClosed_Ici.completeSpace_coe, isEdelsteinContractive_edelsteinNoFixedPtMap,
    not_isMeirKeelerContraction_edelsteinNoFixedPtMap⟩

/-- Negative witness: the identity map on $\mathbb{R}$ is not a Meir–Keeler contraction. -/
theorem not_isMeirKeelerContraction_id : ¬ IsMeirKeelerContraction (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not a Meir–Keeler
contraction. -/
theorem exists_not_isMeirKeelerContraction : ∃ T : ℝ → ℝ, ¬ IsMeirKeelerContraction T :=
  ⟨id, not_isMeirKeelerContraction_id⟩

/-- Half-scaling self-map $T(x) = x / 2$ on the incomplete metric space $(0, 1]$. -/
noncomputable def halfIocMap (x : Set.Ioc (0 : ℝ) 1) : Set.Ioc (0 : ℝ) 1 :=
  ⟨x.val / 2, half_pos x.property.1, by linarith [x.property.2]⟩

/-- Explicit unfolding identity for `halfIocMap`. -/
lemma halfIocMap_def :
    halfIocMap = fun x : Set.Ioc
        (0 : ℝ) 1 ↦ ⟨x.val / 2, half_pos x.property.1, by linarith [x.property.2]⟩ :=
  rfl

/-- Underlying real value of `halfIocMap x`. -/
@[simp, grind =]
lemma coe_halfIocMap (x : Set.Ioc (0 : ℝ) 1) : (halfIocMap x : ℝ) = x.val / 2 :=
  rfl

/-- The half-open interval $(0, 1] \subseteq \mathbb{R}$ is not a complete metric space. -/
theorem not_completeSpace_Ioc_zero_one : ¬ CompleteSpace (Set.Ioc (0 : ℝ) 1) := by
  intro hcomp
  let u : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hu_tend : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_tend : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (p : ℝ)) :=
    (continuous_subtypeVal.tendsto p).comp hp
  have hp0 : (p : ℝ) = 0 := tendsto_nhds_unique hp_tend hu_tend
  exact p.property.1.ne' hp0

/-- `halfIocMap` is a Banach contraction with constant $1 / 2$ on $(0, 1]$. -/
theorem contractingWith_halfIocMap : ContractingWith (1 / 2) halfIocMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_halfIocMap, coe_halfIocMap, Real.dist_eq, Real.dist_eq]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show x.val / 2 - y.val / 2 = (1 / 2 : ℝ) * (x.val - y.val) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `halfIocMap` is a Meir–Keeler contraction on $(0, 1]$. -/
theorem isMeirKeelerContraction_halfIocMap : IsMeirKeelerContraction halfIocMap :=
  contractingWith_halfIocMap.isMeirKeelerContraction

/-- `halfIocMap` has no fixed point in $(0, 1]$. -/
theorem not_isFixedPt_halfIocMap (x : Set.Ioc (0 : ℝ) 1) : ¬ IsFixedPt halfIocMap x := by
  intro hx
  have hval : x.val / 2 = x.val := congr_arg Subtype.val hx
  linarith [x.property.1]

/-- The fixed-point set of `halfIocMap` is empty. -/
theorem fixedPoints_halfIocMap_eq_empty : fixedPoints halfIocMap = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_halfIocMap

/-- Sharpness of completeness in Meir–Keeler's fixed-point theorem: there exists a `Nontrivial`,
nonempty, incomplete metric space and a fixed-point-free Meir–Keeler contraction on it. -/
theorem exists_nontrivial_incomplete_isMeirKeelerContraction_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ Nonempty X ∧ ¬ @CompleteSpace X m.toUniformSpace ∧
        @IsMeirKeelerContraction X m.toPseudoMetricSpace T ∧ fixedPoints T = ∅ := by
  have hnt : Nontrivial (Set.Ioc (0 : ℝ) 1) :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, zero_lt_one, le_rfl⟩,
      fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  have hne : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  exact ⟨Set.Ioc (0 : ℝ) 1, inferInstance, halfIocMap, hnt, hne,
    not_completeSpace_Ioc_zero_one, isMeirKeelerContraction_halfIocMap,
    fixedPoints_halfIocMap_eq_empty⟩

end MeirKeelerWitnesses
