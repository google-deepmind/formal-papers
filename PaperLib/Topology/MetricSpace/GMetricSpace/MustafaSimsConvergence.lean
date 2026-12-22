module

public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic

import Mathlib.Tactic

/-!
# Convergence, Completeness, Induced Metrics, and Weak Commutativity in $G$-Metric Spaces

This module develops sequential convergence, Cauchy sequences, completeness, sequential continuity,
the canonical induced metric $d_G$, and Sessa's weak commutativity on general (possibly asymmetric)
Mustafa–Sims $G$-metric spaces $(X, G)$ satisfying `PaperLib.GMetric.IsMustafaSimsGMetric G`:

1. **Structural $G$-metric inequalities**: additional three-point inequalities for a
   Mustafa–Sims $G$-metric (`PaperLib.GMetric.IsMustafaSimsGMetric.le_pair_add_self`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.pair_le_two_symm`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.le_add_mid`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.le_two_thirds_sum`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.le_three_stars`, and perturbation bounds
   `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_le_max`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_le_triple`,
   `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_pair_le_max`).
2. **Induced metric $d_G$**: `PaperLib.GMetric.mustafaSimsDist G x y = G x y y + G y x x`, the
   induced `MetricSpace` instance `PaperLib.GMetric.IsMustafaSimsGMetric.toMustafaSimsMetricSpace`,
   the symmetric identity $d_G(x, y) = 2 G(x, y, y)$, and the universal two-sided comparison
   $\frac{3}{2} G(x, y, y) \le d_G(x, y) \le 3 G(x, y, y)$.
3. **Sequential convergence, Cauchy sequences, completeness, and sequential continuity**:
   `PaperLib.GMetric.MustafaSimsConvergesTo`, `PaperLib.GMetric.IsMustafaSimsCauchySeq`,
   `PaperLib.GMetric.IsMustafaSimsComplete`, and `PaperLib.GMetric.IsMustafaSimsSeqContinuous`,
   together with the four-way characterization of $G$-convergence, uniqueness of limits,
   subsequence permanence, the two-point Cauchy criterion, and equivalence with `MetricSpace`
   convergence, Cauchyness, and completeness for `toMustafaSimsMetricSpace`.
4. **Weak commutativity**: `PaperLib.GMetric.WeaklyCommuting` and
   `PaperLib.Function.MetricWeaklyCommuting`, showing that commuting self-maps are weakly
   commuting, weakly commuting self-maps are weakly compatible, and in symmetric $G$-metric spaces
   $G$-weak commutativity agrees with metric weak commutativity for $d_G$.

## Main definitions

- `PaperLib.GMetric.mustafaSimsDist`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.toMustafaSimsMetricSpace`: canonical induced metric $d_G$
  and induced `MetricSpace` structure on a Mustafa–Sims $G$-metric space.
- `PaperLib.GMetric.MustafaSimsConvergesTo`, `PaperLib.GMetric.IsMustafaSimsCauchySeq`,
  `PaperLib.GMetric.IsMustafaSimsComplete`, `PaperLib.GMetric.IsMustafaSimsSeqContinuous`:
  sequential convergence, Cauchy sequences, completeness, and sequential continuity.
- `PaperLib.GMetric.WeaklyCommuting`, `PaperLib.Function.MetricWeaklyCommuting`: Sessa's weak
  commutativity for self-map pairs in $G$-metric and pseudometric spaces.

## Main results

- `PaperLib.GMetric.IsMustafaSimsGMetric.le_pair_add_self`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.pair_le_two_symm`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.le_add_mid`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.le_two_thirds_sum`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.le_three_stars`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_le_max`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_le_triple`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.abs_sub_pair_le_max`: structural and perturbation
  inequalities for Mustafa–Sims $G$-metrics.
- `PaperLib.GMetric.mustafaSimsDist_eq_two_mul_of_symm`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.three_halves_le_mustafaSimsDist`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsDist_le_three_mul`: symmetric identity and
  universal comparison bounds for $d_G$.
- `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_self`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_point`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_const`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_unique`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_comp_tendsto`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.MustafaSimsConvergesTo.subseq`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.isMustafaSimsCauchySeq_iff_pair`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.isMustafaSimsCauchySeq_of_convergesTo`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.isMustafaSimsCauchySeq_const`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_metric`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.isMustafaSimsCauchySeq_iff_cauchySeq_metric`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.isMustafaSimsComplete_iff_completeSpace_metric`:
  characterizations of $G$-convergence, $G$-Cauchyness, and $G$-completeness and metric
  equivalences for `toMustafaSimsMetricSpace`.
- `PaperLib.Function.Commute.gMetricWeaklyCommuting`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.eq_comm_of_weaklyCommuting`,
  `PaperLib.GMetric.weaklyCommuting_iff_metricWeaklyCommuting_of_symm`,
  `PaperLib.Function.MetricWeaklyCommuting.symm`,
  `PaperLib.Function.Commute.metricWeaklyCommuting`: properties of weakly commuting pairs and
  equivalence with metric weak commutativity for symmetric $G$-metrics.

## References

- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex
  Anal. (2006).
- S. Sessa, *On a weak commutativity condition of mappings in fixed point considerations*,
  Publ. Inst. Math. (Beograd) (1982).
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  doi:10.1007/978-3-319-10927-5.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York (2003), doi:10.1007/978-0-387-21593-8.
* Talat Nazir, Sergei Silvestrov, *Unique common fixed point results for four weakly commuting
  maps in $G$-metric spaces*, arXiv:2307.11265 (2023) (source licensed under CC BY 4.0).

## Tags

G-metric space, generalized metric space, Mustafa–Sims, induced metric, weak commutativity,
completeness
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.GMetric

/-! ### Structural Inequalities for Mustafa–Sims $G$-Metrics -/

section Inequalities

variable {X : Type*} {G : X → X → X → ℝ}

/-- Two-step bound $G(r, y, s) \le G(r, y, y) + G(y, s, y)$. -/
theorem IsMustafaSimsGMetric.le_pair_add_self (hG : IsMustafaSimsGMetric G) (r y s : X) :
    G r y s ≤ G r y y + G y s y := by
  calc
    G r y s ≤ G r y y + G y y s := hG.rect_ineq r y s y
    _ = G r y y + G y s y := by rw [hG.symm_xzy y y s]

/-- Asymmetry factor bound $G(r, r, u) \le 2 G(u, r, u)$ for any Mustafa–Sims $G$-metric. -/
theorem IsMustafaSimsGMetric.pair_le_two_symm (hG : IsMustafaSimsGMetric G) (r u : X) :
    G r r u ≤ 2 * G u r u := by
  have h1 : G r r u ≤ G r u u + G u r u := hG.rect_ineq r r u u
  have h2 : G r u u = G u r u := hG.symm_yxz r u u
  linarith

/-- Symmetric midpoint bound $G(r, u, s) \le G(r, x, s) + G(x, u, s)$. -/
theorem IsMustafaSimsGMetric.le_add_mid (hG : IsMustafaSimsGMetric G) (r u s x : X) :
    G r u s ≤ G r x s + G x u s := by
  classical
  by_cases hrs : r = s
  · subst hrs
    by_cases hur : u = r
    · subst hur
      rw [hG.self u]
      linarith [hG.nonneg u x u, hG.nonneg x u u]
    · have h1 : G r u r ≤ G u x x + G x r r := by
        rw [hG.symm_yxz r u r]
        exact hG.rect_ineq u r r x
      have h2 : G u x x ≤ G u x r := by
        rw [hG.symm_zyx u x x]
        calc
          G x x u ≤ G x u r := hG.le_of_ne (Ne.symm hur)
          _ = G u x r := hG.symm_yxz x u r
      have h3 : G u x r = G x u r := hG.symm_yxz u x r
      have h4 : G x r r = G r x r := hG.symm_yxz x r r
      linarith
  · have h1 : G r u s ≤ G r x x + G x u s := hG.rect_ineq r u s x
    have h2 : G x x r ≤ G x r s := hG.le_of_ne (Ne.symm hrs)
    have h3 : G r x x = G x x r := hG.symm_zyx r x x
    have h4 : G x r s = G r x s := hG.symm_yxz x r s
    linarith

/-- Averaged triple bound $G(r, u, s) \le \frac{2}{3}(G(r, u, y) + G(r, y, s) + G(y, u, s))$. -/
theorem IsMustafaSimsGMetric.le_two_thirds_sum (hG : IsMustafaSimsGMetric G) (r u s y : X) :
    G r u s ≤ (2 / 3 : ℝ) * (G r u y + G r y s + G y u s) := by
  have h1 : G r u s ≤ G r y s + G y u s := hG.le_add_mid r u s y
  have h2 : G r u s ≤ G r y s + G r u y := by
    calc
      G r u s = G s u r := hG.symm_zyx r u s
      _ ≤ G s y r + G y u r := hG.le_add_mid s u r y
      _ = G r y s + G r u y := by rw [hG.symm_zyx s y r, hG.symm_zyx y u r]
  have h3 : G r u s ≤ G y u s + G r u y := by
    calc
      G r u s = G s r u := hG.symm_zxy r u s
      _ ≤ G s y u + G y r u := hG.le_add_mid s r u y
      _ = G y u s + G r u y := by rw [hG.symm_yzx s y u, hG.symm_yzx y r u]
  linarith

/-- Three-star bound $G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(y, y, s)$ through a common
pivot $y \in X$. -/
theorem IsMustafaSimsGMetric.le_three_stars (hG : IsMustafaSimsGMetric G) (r u s y : X) :
    G r u s ≤ G r y y + G y u y + G y y s := by
  have h1 : G r u s ≤ G r y y + G y u s := hG.rect_ineq r u s y
  have h3 : G y u s ≤ G y u y + G y y s := by
    calc
      G y u s = G u y s := hG.symm_yxz y u s
      _ ≤ G u y y + G y y s := hG.rect_ineq u y s y
      _ = G y u y + G y y s := by rw [hG.symm_yxz u y y]
  linarith

/-- Single-coordinate perturbation bound $|G(r, u, s) - G(r, u, y)| \le \max\{G(y, s, s),
G(s, y, y)\}$. -/
theorem IsMustafaSimsGMetric.abs_sub_le_max (hG : IsMustafaSimsGMetric G) (r u s y : X) :
    |G r u s - G r u y| ≤ max (G y s s) (G s y y) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 : G r u s ≤ G s y y + G r u y := by
      calc
        G r u s = G s r u := hG.symm_zxy r u s
        _ ≤ G s y y + G y r u := hG.rect_ineq s r u y
        _ = G s y y + G r u y := by rw [hG.symm_yzx y r u]
    linarith [le_max_right (G y s s) (G s y y)]
  · have h1 : G r u y ≤ G y s s + G r u s := by
      calc
        G r u y = G y r u := hG.symm_zxy r u y
        _ ≤ G y s s + G s r u := hG.rect_ineq y r u s
        _ = G y s s + G r u s := by rw [hG.symm_yzx s r u]
    linarith [le_max_left (G y s s) (G s y y)]

/-- Triple perturbation bound $|G(r, u, s) - G(r, u, x)| \le G(r, x, s)$. -/
theorem IsMustafaSimsGMetric.abs_sub_le_triple (hG : IsMustafaSimsGMetric G) (r u s x : X) :
    |G r u s - G r u x| ≤ G r x s := by
  classical
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · by_cases hrs : r = s
    · subst hrs
      by_cases hxu : x = u
      · subst hxu
        linarith [hG.nonneg r x x, hG.nonneg r x r]
      · have hle : G r r u ≤ G r u x := hG.le_of_ne hxu
        have heq : G r u r = G r r u := hG.symm_xzy r u r
        linarith [hG.nonneg r x r]
    · have h1 : G r u s ≤ G x x s + G r u x := by
        calc
          G r u s = G s u r := hG.symm_zyx r u s
          _ ≤ G s x x + G x u r := hG.rect_ineq s u r x
          _ = G x x s + G r u x := by rw [hG.symm_zyx s x x, hG.symm_zyx x u r]
      have h2 : G x x s ≤ G x s r := hG.le_of_ne hrs
      have h3 : G x s r = G r x s := hG.symm_zxy x s r
      linarith
  · by_cases hur : u = r
    · subst hur
      by_cases hsx : s = x
      · subst hsx
        linarith [hG.nonneg u s s]
      · have hle : G u u x ≤ G u x s := hG.le_of_ne hsx
        linarith [hG.nonneg u u s]
    · have h1 : G r u x ≤ G s s u + G r x s := by
        calc
          G r u x = G u r x := hG.symm_yxz r u x
          _ ≤ G u s s + G s r x := hG.rect_ineq u r x s
          _ = G s s u + G r x s := by
            rw [hG.symm_zyx u s s, hG.symm_yxz s r x, hG.symm_xzy r s x]
      have h2 : G s s u ≤ G r u s := by
        calc
          G s s u ≤ G s u r := hG.le_of_ne (Ne.symm hur)
          _ = G r u s := by rw [hG.symm_zxy s u r, hG.symm_xzy r s u]
      linarith

/-- Pair perturbation bound $|G(r, u, s) - G(u, s, s)| \le \max\{G(r, s, s), G(s, r, r)\}$. -/
theorem IsMustafaSimsGMetric.abs_sub_pair_le_max (hG : IsMustafaSimsGMetric G) (r u s : X) :
    |G r u s - G u s s| ≤ max (G r s s) (G s r r) := by
  have h := hG.abs_sub_le_max u s r s
  rw [hG.symm_yzx u s r, max_comm] at h
  rw [hG.symm_zxy r u s]
  exact h

end Inequalities

/-! ### Induced Metric $d_G$ on a Mustafa–Sims $G$-Metric Space -/

section InducedMetric

variable {X : Type*}

/-- The canonical metric $d_G(x, y) \coloneqq G(x, y, y) + G(y, x, x)$ associated to a
Mustafa–Sims $G$-metric $G$. -/
@[expose] def mustafaSimsDist (G : X → X → X → ℝ) (x y : X) : ℝ :=
  G x y y + G y x x

/-- Definitional unfolding of `PaperLib.GMetric.mustafaSimsDist`. -/
lemma mustafaSimsDist_def (G : X → X → X → ℝ) (x y : X) :
    mustafaSimsDist G x y = G x y y + G y x x := rfl

/-- Evaluation of `PaperLib.GMetric.mustafaSimsDist`. -/
@[grind =]
lemma mustafaSimsDist_apply (G : X → X → X → ℝ) (x y : X) :
    mustafaSimsDist G x y = G x y y + G y x x := rfl

/-- Symmetry of `PaperLib.GMetric.mustafaSimsDist`. -/
lemma mustafaSimsDist_comm (G : X → X → X → ℝ) (x y : X) :
    mustafaSimsDist G x y = mustafaSimsDist G y x :=
  add_comm _ _

/-- When $G$ is symmetric ($G(x, y, y) = G(y, x, x)$), $d_G(x, y) = 2 G(x, y, y)$. -/
theorem mustafaSimsDist_eq_two_mul_of_symm {G : X → X → X → ℝ}
    (hsym : ∀ x y, G x y y = G y x x) (x y : X) :
    mustafaSimsDist G x y = 2 * G x y y := by
  rw [mustafaSimsDist_apply, ← hsym x y, two_mul]

variable {G : X → X → X → ℝ}

/-- Nonnegativity of `PaperLib.GMetric.mustafaSimsDist`. -/
lemma IsMustafaSimsGMetric.mustafaSimsDist_nonneg (hG : IsMustafaSimsGMetric G) (x y : X) :
    0 ≤ mustafaSimsDist G x y :=
  add_nonneg (hG.nonneg x y y) (hG.nonneg y x x)

/-- Diagonal vanishing of `PaperLib.GMetric.mustafaSimsDist`. -/
lemma IsMustafaSimsGMetric.mustafaSimsDist_self (hG : IsMustafaSimsGMetric G) (x : X) :
    mustafaSimsDist G x x = 0 := by
  simp [mustafaSimsDist_apply, hG.self x]

/-- Separation of points for `PaperLib.GMetric.mustafaSimsDist`. -/
lemma IsMustafaSimsGMetric.mustafaSimsDist_eq_zero (hG : IsMustafaSimsGMetric G) {x y : X} :
    mustafaSimsDist G x y = 0 ↔ x = y := by
  constructor
  · intro h0
    simp only [mustafaSimsDist_apply] at h0
    have h1 : G x y y = 0 := by
      linarith [hG.nonneg x y y, hG.nonneg y x x]
    exact (hG.eq_zero_iff.mp h1).1
  · rintro rfl
    exact hG.mustafaSimsDist_self x

/-- Triangle inequality for `PaperLib.GMetric.mustafaSimsDist`. -/
lemma IsMustafaSimsGMetric.mustafaSimsDist_triangle (hG : IsMustafaSimsGMetric G) (x y z : X) :
    mustafaSimsDist G x z ≤ mustafaSimsDist G x y + mustafaSimsDist G y z := by
  have h1 : G x z z ≤ G x y y + G y z z := hG.rect_ineq x z z y
  have h2 : G z x x ≤ G z y y + G y x x := hG.rect_ineq z x x y
  simp only [mustafaSimsDist_apply]
  linarith

/-- Canonical `MetricSpace` structure on $X$ induced by $d_G(x, y) = G(x, y, y) + G(y, x, x)$. -/
@[expose, instance_reducible]
noncomputable def IsMustafaSimsGMetric.toMustafaSimsMetricSpace (hG : IsMustafaSimsGMetric G) :
    MetricSpace X where
  dist := mustafaSimsDist G
  dist_self := hG.mustafaSimsDist_self
  dist_comm := mustafaSimsDist_comm G
  dist_triangle := hG.mustafaSimsDist_triangle
  eq_of_dist_eq_zero := hG.mustafaSimsDist_eq_zero.mp

lemma IsMustafaSimsGMetric.toMustafaSimsMetricSpace_dist (hG : IsMustafaSimsGMetric G)
    (x y : X) :
    @Dist.dist X hG.toMustafaSimsMetricSpace.toDist x y = mustafaSimsDist G x y := rfl

/-- Universal lower comparison $\frac{3}{2} G(x, y, y) \le d_G(x, y)$. -/
theorem IsMustafaSimsGMetric.three_halves_le_mustafaSimsDist (hG : IsMustafaSimsGMetric G)
    (x y : X) : (3 / 2 : ℝ) * G x y y ≤ mustafaSimsDist G x y := by
  have h1 : G x y y ≤ 2 * G y x x := by
    simpa [hG.symm_zyx x y y, hG.symm_yxz y x x] using hG.pair_le_two_symm y x
  rw [mustafaSimsDist_apply]
  linarith

/-- Universal upper comparison $d_G(x, y) \le 3 G(x, y, y)$. -/
theorem IsMustafaSimsGMetric.mustafaSimsDist_le_three_mul (hG : IsMustafaSimsGMetric G)
    (x y : X) : mustafaSimsDist G x y ≤ 3 * G x y y := by
  have h1 : G y x x ≤ 2 * G x y y := by
    simpa [hG.symm_zyx y x x, hG.symm_yxz x y y] using hG.pair_le_two_symm x y
  rw [mustafaSimsDist_apply]
  linarith

end InducedMetric

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Convergence

variable {X : Type*}

/-- A sequence `xseq : ℕ → X` *$G$-converges* to `x ∈ X` if for every `ε > 0` there exists
`N : ℕ` such that `G x (xseq m) (xseq n) < ε` for all `m, n ≥ N`. -/
@[expose] def MustafaSimsConvergesTo (G : X → X → X → ℝ) (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → G x (xseq m) (xseq n) < ε

/-- Definitional unfolding of `PaperLib.GMetric.MustafaSimsConvergesTo`. -/
lemma mustafaSimsConvergesTo_def (G : X → X → X → ℝ) (xseq : ℕ → X) (x : X) :
    MustafaSimsConvergesTo G xseq x =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → G x (xseq m) (xseq n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.MustafaSimsConvergesTo`. -/
@[grind =]
lemma mustafaSimsConvergesTo_iff {G : X → X → X → ℝ} {xseq : ℕ → X} {x : X} :
    MustafaSimsConvergesTo G xseq x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → G x (xseq m) (xseq n) < ε := Iff.rfl

/-- A sequence `xseq : ℕ → X` is *$G$-Cauchy* if for every `ε > 0` there exists `N : ℕ` such
that `G (xseq n) (xseq m) (xseq l) < ε` for all `n, m, l ≥ N`. -/
@[expose] def IsMustafaSimsCauchySeq (G : X → X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n m l, N ≤ n → N ≤ m → N ≤ l → G (xseq n) (xseq m) (xseq l) < ε

/-- Definitional unfolding of `PaperLib.GMetric.IsMustafaSimsCauchySeq`. -/
lemma isMustafaSimsCauchySeq_def (G : X → X → X → ℝ) (xseq : ℕ → X) :
    IsMustafaSimsCauchySeq G xseq =
      (∀ ε > 0, ∃ N : ℕ, ∀ n m l, N ≤ n → N ≤ m → N ≤ l → G (xseq n) (xseq m) (xseq l) < ε) :=
  rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsMustafaSimsCauchySeq`. -/
@[grind =]
lemma isMustafaSimsCauchySeq_iff {G : X → X → X → ℝ} {xseq : ℕ → X} :
    IsMustafaSimsCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n m l, N ≤ n → N ≤ m → N ≤ l → G (xseq n) (xseq m) (xseq l) < ε :=
  Iff.rfl

/-- A Mustafa–Sims $G$-metric space $(X, G)$ is *$G$-complete* if every $G$-Cauchy sequence in
$X$ $G$-converges to some point of $X$. -/
@[expose] def IsMustafaSimsComplete (G : X → X → X → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsMustafaSimsCauchySeq G xseq → ∃ x : X, MustafaSimsConvergesTo G xseq x

/-- Definitional unfolding of `PaperLib.GMetric.IsMustafaSimsComplete`. -/
lemma isMustafaSimsComplete_def (G : X → X → X → ℝ) :
    IsMustafaSimsComplete G =
      (∀ xseq : ℕ → X, IsMustafaSimsCauchySeq G xseq → ∃ x : X, MustafaSimsConvergesTo G xseq x) :=
  rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsMustafaSimsComplete`. -/
@[grind =]
lemma isMustafaSimsComplete_iff {G : X → X → X → ℝ} :
    IsMustafaSimsComplete G ↔
      ∀ xseq : ℕ → X, IsMustafaSimsCauchySeq G xseq → ∃ x : X, MustafaSimsConvergesTo G xseq x :=
  Iff.rfl

/-- A self-map `f : X → X` is *sequentially continuous* with respect to `G` if `xseq →_G x`
implies `f ∘ xseq →_G f x`. -/
@[expose] def IsMustafaSimsSeqContinuous (G : X → X → X → ℝ) (f : X → X) : Prop :=
  ∀ (xseq : ℕ → X) (x : X),
    MustafaSimsConvergesTo G xseq x → MustafaSimsConvergesTo G (fun n ↦ f (xseq n)) (f x)

/-- Definitional unfolding of `PaperLib.GMetric.IsMustafaSimsSeqContinuous`. -/
lemma isMustafaSimsSeqContinuous_def (G : X → X → X → ℝ) (f : X → X) :
    IsMustafaSimsSeqContinuous G f =
      (∀ (xseq : ℕ → X) (x : X),
        MustafaSimsConvergesTo G xseq x → MustafaSimsConvergesTo G (fun n ↦ f (xseq n)) (f x)) :=
  rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsMustafaSimsSeqContinuous`. -/
@[grind =]
lemma isMustafaSimsSeqContinuous_iff {G : X → X → X → ℝ} {f : X → X} :
    IsMustafaSimsSeqContinuous G f ↔
      ∀ (xseq : ℕ → X) (x : X),
        MustafaSimsConvergesTo G xseq x → MustafaSimsConvergesTo G (fun n ↦ f (xseq n)) (f x) :=
  Iff.rfl

variable {G : X → X → X → ℝ}

/-- Equivalence between $G$-convergence `xseq →_G x` and `G (xseq n) (xseq n) x → 0`. -/
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_self
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X} :
    MustafaSimsConvergesTo G xseq x ↔
      Tendsto (fun n ↦ G (xseq n) (xseq n) x) atTop (𝓝 0) := by
  rw [mustafaSimsConvergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _), hG.symm_zxy (xseq n) (xseq n) x]
    exact hN n n hn hn
  · intro h ε hε
    rcases h (ε / 4) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hm' : G x (xseq m) (xseq m) < ε / 4 := by
      have hd := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _),
        hG.symm_zxy (xseq m) (xseq m) x] at hd
    have hn' : G x (xseq n) (xseq n) < ε / 4 := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _),
        hG.symm_zxy (xseq n) (xseq n) x] at hd
    have hrect : G x (xseq m) (xseq n) ≤ G (xseq m) x x + G x x (xseq n) := by
      rw [hG.symm_yxz x (xseq m) (xseq n)]
      exact hG.rect_ineq (xseq m) x (xseq n) x
    have h1 : G (xseq m) x x ≤ 2 * G x (xseq m) (xseq m) := by
      simpa [hG.symm_zyx (xseq m) x x, hG.symm_yxz x (xseq m) (xseq m)] using
        hG.pair_le_two_symm x (xseq m)
    have h2 : G x x (xseq n) ≤ 2 * G x (xseq n) (xseq n) := by
      simpa [hG.symm_yxz (xseq n) x (xseq n)] using hG.pair_le_two_symm x (xseq n)
    linarith

/-- Equivalence between $G$-convergence `xseq →_G x` and `G (xseq n) x x → 0`. -/
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_point
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X} :
    MustafaSimsConvergesTo G xseq x ↔
      Tendsto (fun n ↦ G (xseq n) x x) atTop (𝓝 0) := by
  rw [hG.mustafaSimsConvergesTo_iff_tendsto_self, Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd ⊢
    have hle : G (xseq n) x x ≤ 2 * G (xseq n) (xseq n) x := by
      have hp := hG.pair_le_two_symm x (xseq n)
      rw [hG.symm_zyx x x (xseq n), hG.symm_xzy (xseq n) x (xseq n)] at hp
      exact hp
    linarith
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd ⊢
    have hle : G (xseq n) (xseq n) x ≤ 2 * G (xseq n) x x := by
      have hp := hG.pair_le_two_symm (xseq n) x
      rw [hG.symm_yxz x (xseq n) x] at hp
      exact hp
    linarith

/-- Every constant sequence $G$-converges to its constant value. -/
@[simp]
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_const (hG : IsMustafaSimsGMetric G)
    (x : X) : MustafaSimsConvergesTo G (fun _ ↦ x) x := by
  rw [hG.mustafaSimsConvergesTo_iff_tendsto_self]
  simp only [hG.self x, tendsto_const_nhds]

/-- Limits of $G$-convergent sequences are unique. -/
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_unique
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x y : X}
    (hx : MustafaSimsConvergesTo G xseq x) (hy : MustafaSimsConvergesTo G xseq y) :
    x = y := by
  have htx := hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hx
  have hty := hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hy
  have hadd : Tendsto (fun n ↦ 2 * (G (xseq n) x x + G (xseq n) y y)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (htx.add hty).const_mul 2
  have hle : G x y y ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hadd (Eventually.of_forall fun n ↦ ?_)
    have hp : G x (xseq n) (xseq n) ≤ 2 * G (xseq n) x x := by
      have h0 := hG.pair_le_two_symm (xseq n) x
      rw [hG.symm_yxz x (xseq n) x, hG.symm_zyx (xseq n) (xseq n) x] at h0
      exact h0
    have hrect : G x y y ≤ G x (xseq n) (xseq n) + G (xseq n) y y :=
      hG.rect_ineq x y y (xseq n)
    have hy0 : 0 ≤ G (xseq n) y y := hG.nonneg (xseq n) y y
    dsimp only
    linarith
  have h0 : G x y y = 0 := le_antisymm hle (hG.nonneg x y y)
  exact (hG.eq_zero_iff.mp h0).1

/-- Reindexing a $G$-convergent sequence along any `φ : ℕ → ℕ` tending to `Filter.atTop`
preserves $G$-convergence. -/
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_comp_tendsto
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hx : MustafaSimsConvergesTo G xseq x) :
    MustafaSimsConvergesTo G (xseq ∘ φ) x :=
  hG.mustafaSimsConvergesTo_iff_tendsto_point.mpr
    ((hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hx).comp hφ)

/-- Every subsequence of a $G$-convergent sequence $G$-converges to the same limit. -/
theorem IsMustafaSimsGMetric.MustafaSimsConvergesTo.subseq
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hx : MustafaSimsConvergesTo G xseq x) :
    MustafaSimsConvergesTo G (xseq ∘ φ) x :=
  hG.mustafaSimsConvergesTo_comp_tendsto hφ.tendsto_atTop hx

/-- Two-point characterization of $G$-Cauchy sequences: `xseq` is $G$-Cauchy if and only if
`G (xseq n) (xseq m) (xseq m) → 0` as `n, m → ∞`. -/
theorem IsMustafaSimsGMetric.isMustafaSimsCauchySeq_iff_pair
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} :
    IsMustafaSimsCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → G (xseq n) (xseq m) (xseq m) < ε := by
  rw [isMustafaSimsCauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n m hn hm ↦ hN n m m hn hm hm⟩
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun n m l hn hm hl ↦ ?_⟩
    calc
      G (xseq n) (xseq m) (xseq l)
          ≤ G (xseq n) (xseq l) (xseq l) + G (xseq l) (xseq m) (xseq l) :=
            hG.rect_ineq (xseq n) (xseq m) (xseq l) (xseq l)
      _ = G (xseq n) (xseq l) (xseq l) + G (xseq m) (xseq l) (xseq l) := by
            rw [hG.symm_yxz (xseq l) (xseq m) (xseq l)]
      _ < ε / 2 + ε / 2 := add_lt_add (hN n l hn hl) (hN m l hm hl)
      _ = ε := add_halves ε

/-- Every $G$-convergent sequence is $G$-Cauchy. -/
theorem IsMustafaSimsGMetric.isMustafaSimsCauchySeq_of_convergesTo
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X}
    (hx : MustafaSimsConvergesTo G xseq x) : IsMustafaSimsCauchySeq G xseq := by
  rw [hG.isMustafaSimsCauchySeq_iff_pair]
  have hpt := Metric.tendsto_atTop.mp (hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hx)
  have hself := Metric.tendsto_atTop.mp (hG.mustafaSimsConvergesTo_iff_tendsto_self.mp hx)
  intro ε hε
  rcases hpt (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hself (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n m hn hm ↦ ?_⟩
  have hn' : G (xseq n) x x < ε / 2 := by
    have hd := hN₁ n ((le_max_left _ _).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
  have hm' : G x (xseq m) (xseq m) < ε / 2 := by
    have hd := hN₂ m ((le_max_right _ _).trans hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _),
      hG.symm_zxy (xseq m) (xseq m) x] at hd
  calc
    G (xseq n) (xseq m) (xseq m) ≤ G (xseq n) x x + G x (xseq m) (xseq m) :=
      hG.rect_ineq (xseq n) (xseq m) (xseq m) x
    _ < ε / 2 + ε / 2 := add_lt_add hn' hm'
    _ = ε := add_halves ε

/-- Every constant sequence in a Mustafa–Sims $G$-metric space is $G$-Cauchy. -/
@[simp]
theorem IsMustafaSimsGMetric.isMustafaSimsCauchySeq_const (hG : IsMustafaSimsGMetric G)
    (x : X) : IsMustafaSimsCauchySeq G (fun _ ↦ x) :=
  hG.isMustafaSimsCauchySeq_of_convergesTo (hG.mustafaSimsConvergesTo_const x)

/-- Sequential $G$-convergence coincides with convergence in the induced metric space
`hG.toMustafaSimsMetricSpace`. -/
theorem IsMustafaSimsGMetric.mustafaSimsConvergesTo_iff_tendsto_metric
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} {x : X} :
    MustafaSimsConvergesTo G xseq x ↔
      @Tendsto ℕ X xseq atTop
        (@nhds X hG.toMustafaSimsMetricSpace.toUniformSpace.toTopologicalSpace x) := by
  let inst : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [hG.mustafaSimsConvergesTo_iff_tendsto_point, Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h (ε / 3) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)] at hd
    rw [hG.toMustafaSimsMetricSpace_dist]
    have hle := hG.mustafaSimsDist_le_three_mul (xseq n) x
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_apply] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG.nonneg _ _ _)]
    linarith [hG.nonneg x (xseq n) (xseq n)]

/-- $G$-Cauchy sequences coincide with Cauchy sequences in `hG.toMustafaSimsMetricSpace`. -/
theorem IsMustafaSimsGMetric.isMustafaSimsCauchySeq_iff_cauchySeq_metric
    (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} :
    IsMustafaSimsCauchySeq G xseq ↔
      @CauchySeq X ℕ hG.toMustafaSimsMetricSpace.toUniformSpace _ xseq := by
  let inst : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [hG.isMustafaSimsCauchySeq_iff_pair, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_apply]
    linarith [hN m n hm hn, hN n m hn hm]
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n m hn hm ↦ ?_⟩
    have hd := hN n hn m hm
    rw [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_apply] at hd
    linarith [hG.nonneg (xseq m) (xseq n) (xseq n)]

/-- $G$-completeness coincides with completeness of `hG.toMustafaSimsMetricSpace`. -/
theorem IsMustafaSimsGMetric.isMustafaSimsComplete_iff_completeSpace_metric
    (hG : IsMustafaSimsGMetric G) :
    IsMustafaSimsComplete G ↔
      @CompleteSpace X hG.toMustafaSimsMetricSpace.toUniformSpace := by
  let inst : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [isMustafaSimsComplete_iff]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq (hG.isMustafaSimsCauchySeq_iff_cauchySeq_metric.mpr hx) with ⟨x, hconv⟩
    exact ⟨x, hG.mustafaSimsConvergesTo_iff_tendsto_metric.mp hconv⟩
  · intro h xseq hx
    have hcomp : @CompleteSpace X inst.toUniformSpace := h
    rcases @cauchySeq_tendsto_of_complete X ℕ inst.toUniformSpace _ hcomp xseq
        (hG.isMustafaSimsCauchySeq_iff_cauchySeq_metric.mp hx) with ⟨x, hconv⟩
    exact ⟨x, hG.mustafaSimsConvergesTo_iff_tendsto_metric.mpr hconv⟩

end Convergence

/-! ### Weak Commutativity in Metric and $G$-Metric Spaces -/

section WeakCommutativity

variable {X : Type*}

/-- Two self-maps $f, g : X \to X$ on a $G$-metric space $(X, G)$ are *weakly commuting*
if $G(f(g(x)), g(f(x)), g(f(x))) \le G(f(x), g(x), g(x))$ for all $x \in X$. -/
@[expose] def WeaklyCommuting (G : X → X → X → ℝ) (f g : X → X) : Prop :=
  ∀ x : X, G (f (g x)) (g (f x)) (g (f x)) ≤ G (f x) (g x) (g x)

/-- Definitional unfolding of `PaperLib.GMetric.WeaklyCommuting`. -/
lemma weaklyCommuting_def (G : X → X → X → ℝ) (f g : X → X) :
    WeaklyCommuting G f g =
      ∀ x : X, G (f (g x)) (g (f x)) (g (f x)) ≤ G (f x) (g x) (g x) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.WeaklyCommuting`. -/
@[grind =]
lemma weaklyCommuting_iff {G : X → X → X → ℝ} {f g : X → X} :
    WeaklyCommuting G f g ↔
      ∀ x : X, G (f (g x)) (g (f x)) (g (f x)) ≤ G (f x) (g x) (g x) := Iff.rfl

/-- Every $G$-weakly commuting pair of self-maps satisfies `f (g x) = g (f x)` at every
coincidence point `f x = g x`. -/
theorem IsMustafaSimsGMetric.eq_comm_of_weaklyCommuting {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {f g : X → X} (hwc : WeaklyCommuting G f g)
    {x : X} (hcoinc : f x = g x) : f (g x) = g (f x) := by
  have hle : G (f (g x)) (g (f x)) (g (f x)) ≤ 0 := by
    calc
      G (f (g x)) (g (f x)) (g (f x)) ≤ G (f x) (g x) (g x) := hwc x
      _ = G (g x) (g x) (g x) := by rw [hcoinc]
      _ = 0 := hG.self (g x)
  have h0 : G (f (g x)) (g (f x)) (g (f x)) = 0 := le_antisymm hle (hG.nonneg _ _ _)
  exact (hG.eq_zero_iff.mp h0).1

/-- In a symmetric $G$-metric space, $G$-weak commutativity coincides with metric weak
commutativity for $d_G$. -/
theorem weaklyCommuting_iff_metricWeaklyCommuting_of_symm
    {G : X → X → X → ℝ} (hsym : ∀ x y, G x y y = G y x x) (f g : X → X) :
    WeaklyCommuting G f g ↔
      ∀ x : X, mustafaSimsDist G (f (g x)) (g (f x)) ≤ mustafaSimsDist G (f x) (g x) := by
  simp only [weaklyCommuting_iff, mustafaSimsDist_eq_two_mul_of_symm hsym]
  exact ⟨fun h x ↦ mul_le_mul_of_nonneg_left (h x) (by norm_num),
    fun h x ↦ le_of_mul_le_mul_left (h x) (by norm_num)⟩

end WeakCommutativity

end PaperLib.GMetric

namespace PaperLib.Function

/-- Commuting self-maps are $G$-weakly commuting. -/
theorem Commute.gMetricWeaklyCommuting {X : Type*} {G : X → X → X → ℝ}
    (hG : PaperLib.GMetric.IsMustafaSimsGMetric G) {f g : X → X}
    (h : _root_.Function.Commute f g) :
    PaperLib.GMetric.WeaklyCommuting G f g := by
  intro x
  rw [h x, hG.self]
  exact hG.nonneg _ _ _

section MetricWeaklyCommuting

variable {X : Type*} [PseudoMetricSpace X]

/-- Sessa's weak commutativity in a pseudometric space: two self-maps $f, g : X \to X$ are
*weakly commuting* if $d(f(g(x)), g(f(x))) \le d(f(x), g(x))$ for all $x \in X$. -/
@[expose] def MetricWeaklyCommuting (f g : X → X) : Prop :=
  ∀ x : X, dist (f (g x)) (g (f x)) ≤ dist (f x) (g x)

/-- Definitional unfolding of `PaperLib.Function.MetricWeaklyCommuting`. -/
lemma metricWeaklyCommuting_def (f g : X → X) :
    MetricWeaklyCommuting f g = ∀ x : X, dist (f (g x)) (g (f x)) ≤ dist (f x) (g x) := rfl

/-- Unfolding characterization of `PaperLib.Function.MetricWeaklyCommuting`. -/
@[grind =]
lemma metricWeaklyCommuting_iff {f g : X → X} :
    MetricWeaklyCommuting f g ↔ ∀ x : X, dist (f (g x)) (g (f x)) ≤ dist (f x) (g x) := Iff.rfl

/-- Symmetry of metric weak commutativity. -/
theorem MetricWeaklyCommuting.symm {f g : X → X} (h : MetricWeaklyCommuting f g) :
    MetricWeaklyCommuting g f := by
  intro x
  simpa only [dist_comm] using h x

/-- Commuting self-maps on a pseudometric space are weakly commuting. -/
theorem Commute.metricWeaklyCommuting {f g : X → X} (h : _root_.Function.Commute f g) :
    MetricWeaklyCommuting f g := by
  intro x
  simp [h x]

end MetricWeaklyCommuting

end PaperLib.Function
