module

public import PaperLib.Topology.FixedPoint.WeakContraction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equivalent Sequences, Jungck Compatibility, and Jungck $g$-Contractions

This module develops equivalent and non-Cauchy equivalent sequences in pseudometric and metric
spaces (`Metric.EquivSeq`, `Metric.NonCauchyEquivSeq`), Jungck's sequential compatibility for pairs
of self-mappings (`Function.MetricCompatible`), and Jungck's $g$-contractions
(`IsJungckContraction`) together with Jungck's common fixed-point theorem on complete metric
spaces and separating witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.EquivSeq`, `Metric.NonCauchyEquivSeq`, `Metric.EquivSeq.tendsto_iff`,
  `Metric.EquivSeq.cauchySeq_iff`, `Metric.EquivSeq.exists_tendsto_of_cauchySeq`,
  `Metric.EquivSeq.eq_of_tendsto`: equivalent and non-Cauchy equivalent sequences, limit transfer,
  Cauchy transfer, and shared limit convergence on complete metric spaces.
- `Function.MetricCompatible`, `Function.MetricCompatible.symm`, `Function.metricCompatible_comm`,
  `Function.Commute.metricCompatible`, `Function.MetricCompatible.weaklyCompatible`,
  `Function.MetricCompatible.restrict`, `Function.MetricCompatible.apply_eq_of_tendsto`: Jungck
  sequential compatibility, symmetry, bridge to weak compatibility, invariant-subset restriction,
  coincidence extraction at shared sequential limits, and separating witnesses on $\mathbb{R}$.
- `IsJungckContraction`, `IsJungckContraction.exists_iter_eq`,
  `IsJungckContraction.cauchySeq_comp_of_eq`, `IsJungckContraction.eq_of_commonFixedPt`,
  `IsJungckContraction.existsUnique_commonFixedPt`: Jungck $g$-contractions, Jungck-iteration
  Cauchy convergence, uniqueness and existence of common fixed points on complete metric spaces,
  and positive and negative witnesses on $\mathbb{R}$.

## References

* Dev Raj Joshi, Sanjay Mishra, Piyush Kumar Tripathi, *Common Fixed Points of Co-Cyclic and
  Sub-Cyclic Mappings in Complete Metric Spaces*, arXiv:2609.12492 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Metric

section EquivalentSequences

open Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Two sequences $(x_n)_{n \ge 0}$ and $(y_n)_{n \ge 0}$ in a pseudometric space are
*equivalent* if $\lim_{n \to \infty} d(x_n, y_n) = 0$. -/
def EquivSeq (x y : ℕ → X) : Prop :=
  Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)

/-- Unfolding identity for `Metric.EquivSeq x y`. -/
lemma equivSeq_def (x y : ℕ → X) :
    EquivSeq x y = Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) :=
  rfl

/-- Unfolding characterization of `Metric.EquivSeq x y`. -/
@[simp, grind =]
lemma equivSeq_iff {x y : ℕ → X} :
    EquivSeq x y ↔ Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Every sequence in a pseudometric space is equivalent to itself. -/
theorem equivSeq_self (x : ℕ → X) : EquivSeq x x := by
  simp [equivSeq_iff]

/-- Equivalence of sequences is symmetric. -/
lemma EquivSeq.symm {x y : ℕ → X} (h : EquivSeq x y) : EquivSeq y x := by
  simpa only [equivSeq_iff, dist_comm] using h

/-- Symmetry equivalence for `Metric.EquivSeq`. -/
theorem equivSeq_comm {x y : ℕ → X} : EquivSeq x y ↔ EquivSeq y x :=
  ⟨EquivSeq.symm, EquivSeq.symm⟩

/-- Equivalence of sequences is transitive. -/
theorem EquivSeq.trans {x y z : ℕ → X} (hxy : EquivSeq x y) (hyz : EquivSeq y z) :
    EquivSeq x z := by
  rw [equivSeq_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hxy.add hyz) (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _)

/-- Equivalent sequences in a pseudometric space converge to the exact same limits. -/
theorem EquivSeq.tendsto_iff {x y : ℕ → X} (hxy : EquivSeq x y) {z : X} :
    Tendsto x atTop (𝓝 z) ↔ Tendsto y atTop (𝓝 z) := by
  constructor <;> intro hz
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hxy.symm.add (tendsto_iff_dist_tendsto_zero.mp hz))
      (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (x n) _)
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hxy.add (tendsto_iff_dist_tendsto_zero.mp hz))
      (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (y n) _)

private lemma cauchySeq_of_equivSeq {x y : ℕ → X}
    (hx : CauchySeq x) (hxy : EquivSeq x y) : CauchySeq y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hx (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hxy (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hm1 : dist (x m) (y m) < ε / 3 := by
    have h0 := hN₂ m (le_of_max_le_right hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  have hn1 : dist (x n) (y n) < ε / 3 := by
    have h0 := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  have hmn : dist (x m) (x n) < ε / 3 :=
    hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  linarith [dist_triangle (y m) (x m) (y n), dist_triangle (x m) (x n) (y n),
    dist_comm (y m) (x m)]

/-- Equivalent sequences in a pseudometric space are simultaneously Cauchy or non-Cauchy. -/
theorem EquivSeq.cauchySeq_iff {x y : ℕ → X} (hxy : EquivSeq x y) :
    CauchySeq x ↔ CauchySeq y :=
  ⟨fun h ↦ cauchySeq_of_equivSeq h hxy, fun h ↦ cauchySeq_of_equivSeq h hxy.symm⟩

/-- On a metric space, limits of convergent equivalent sequences coincide. -/
theorem EquivSeq.eq_of_tendsto {Y : Type*} [MetricSpace Y] {x y : ℕ → Y}
    (hxy : EquivSeq x y) {z₁ z₂ : Y} (hx : Tendsto x atTop (𝓝 z₁))
    (hy : Tendsto y atTop (𝓝 z₂)) : z₁ = z₂ :=
  tendsto_nhds_unique hx (hxy.tendsto_iff.mpr hy)

/-- On a complete metric space, any two equivalent Cauchy sequences converge to a common
limit point. -/
theorem EquivSeq.exists_tendsto_of_cauchySeq {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {x y : ℕ → Y} (hx : CauchySeq x) (hy : CauchySeq y) (hxy : EquivSeq x y) :
    ∃ z : Y, Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨zx, hzx⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨zy, hzy⟩ := cauchySeq_tendsto_of_complete hy
  exact ⟨zx, hzx, hxy.eq_of_tendsto hzx hzy ▸ hzy⟩

/-- Two sequences $(x_n)_{n \ge 0}$ and $(y_n)_{n \ge 0}$ in a pseudometric space are
*non-Cauchy equivalent* if neither is Cauchy and $\lim_{n \to \infty} d(x_n, y_n) = 0$. -/
def NonCauchyEquivSeq (x y : ℕ → X) : Prop :=
  ¬ CauchySeq x ∧ ¬ CauchySeq y ∧ EquivSeq x y

/-- Unfolding identity for `Metric.NonCauchyEquivSeq x y`. -/
lemma nonCauchyEquivSeq_def (x y : ℕ → X) :
    NonCauchyEquivSeq x y = (¬ CauchySeq x ∧ ¬ CauchySeq y ∧ EquivSeq x y) :=
  rfl

/-- Unfolding characterization of `Metric.NonCauchyEquivSeq x y`. -/
@[simp, grind =]
lemma nonCauchyEquivSeq_iff {x y : ℕ → X} :
    NonCauchyEquivSeq x y ↔ ¬ CauchySeq x ∧ ¬ CauchySeq y ∧ EquivSeq x y :=
  Iff.rfl

/-- When two sequences are equivalent, they are non-Cauchy equivalent iff the first is not
Cauchy. -/
theorem nonCauchyEquivSeq_iff_of_equivSeq {x y : ℕ → X} (hxy : EquivSeq x y) :
    NonCauchyEquivSeq x y ↔ ¬ CauchySeq x :=
  ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hy ↦ hx (hxy.cauchySeq_iff.mpr hy), hxy⟩⟩

/-- Canonical Cauchy equivalent sequences $x_n = 2 - 1/n$ and $y_n = 2 + 1/n$ on $\mathbb{R}$,
both converging to $2$. -/
theorem equivSeq_two_sub_add_one_div :
    let x : ℕ → ℝ := fun n ↦ 2 - 1 / (n : ℝ)
    let y : ℕ → ℝ := fun n ↦ 2 + 1 / (n : ℝ)
    CauchySeq x ∧ CauchySeq y ∧ EquivSeq x y ∧
      Tendsto x atTop (𝓝 2) ∧ Tendsto y atTop (𝓝 2) := by
  intro x y
  have hx : Tendsto x atTop (𝓝 2) := by
    simpa [x] using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have hy : Tendsto y atTop (𝓝 2) := by
    simpa [y] using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have heq : EquivSeq x y := by
    rw [equivSeq_iff]
    have hdist : (fun n : ℕ ↦ dist (x n) (y n)) = fun n : ℕ ↦ (2 : ℝ) * (1 / (n : ℝ)) := by
      ext n
      simp only [x, y, Real.dist_eq]
      have hsub : (2 : ℝ) - 1 / (n : ℝ) - (2 + 1 / (n : ℝ)) = -(2 * (1 / (n : ℝ))) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdist]
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  exact ⟨hx.cauchySeq, hy.cauchySeq, heq, hx, hy⟩

/-- Canonical non-Cauchy equivalent sequences $x_n = n^2$ and $y_n = n^2 + 1/n$ on $\mathbb{R}$. -/
theorem nonCauchyEquivSeq_sq_add_one_div :
    NonCauchyEquivSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ) ^ 2 + 1 / (n : ℝ)) := by
  have heq : EquivSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ) ^ 2 + 1 / (n : ℝ)) := by
    rw [equivSeq_iff]
    have hdist : (fun n : ℕ ↦ dist ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1 / (n : ℝ))) =
        fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
      ext n
      simp only [Real.dist_eq]
      have hsub : (n : ℝ) ^ 2 - ((n : ℝ) ^ 2 + 1 / (n : ℝ)) = -(1 / (n : ℝ)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdist]
    exact tendsto_one_div_atTop_nhds_zero_nat
  rw [nonCauchyEquivSeq_iff_of_equivSeq heq]
  intro hcauchy
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
  have h1 := hN (N + 1) (by omega) N le_rfl
  have hsub : ((N + 1 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 = 2 * (N : ℝ) + 1 := by
    push_cast
    ring
  rw [Real.dist_eq, hsub, abs_of_pos (by positivity)] at h1
  linarith

end EquivalentSequences

end Metric

namespace Function

section MetricCompatible

open Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Two self-mappings $f, g : X \to X$ on a pseudometric space are *compatible* (in the sense of
Jungck) if $\lim_{n \to \infty} d(f(g(x_n)), g(f(x_n))) = 0$ whenever $(x_n)_{n \ge 0}$ is a
sequence in $X$ with $\lim_{n \to \infty} f(x_n) = \lim_{n \to \infty} g(x_n) = z$ for some
$z \in X$. -/
def MetricCompatible (f g : X → X) : Prop :=
  ∀ (x : ℕ → X) (z : X),
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) →
    Tendsto (fun n ↦ g (x n)) atTop (𝓝 z) →
    Tendsto (fun n ↦ dist (f (g (x n))) (g (f (x n)))) atTop (𝓝 0)

/-- Unfolding identity for `Function.MetricCompatible f g`. -/
lemma metricCompatible_def (f g : X → X) :
    MetricCompatible f g = ∀ (x : ℕ → X) (z : X),
      Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) →
      Tendsto (fun n ↦ g (x n)) atTop (𝓝 z) →
      Tendsto (fun n ↦ dist (f (g (x n))) (g (f (x n)))) atTop (𝓝 0) :=
  rfl

/-- Unfolding characterization of `Function.MetricCompatible f g`. -/
@[simp, grind =]
lemma metricCompatible_iff {f g : X → X} :
    MetricCompatible f g ↔ ∀ (x : ℕ → X) (z : X),
      Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) →
      Tendsto (fun n ↦ g (x n)) atTop (𝓝 z) →
      Tendsto (fun n ↦ dist (f (g (x n))) (g (f (x n)))) atTop (𝓝 0) :=
  Iff.rfl

/-- Sequential compatibility is symmetric in its two arguments. -/
lemma MetricCompatible.symm {f g : X → X} (h : MetricCompatible f g) : MetricCompatible g f := by
  intro x z hg hf
  simpa only [dist_comm] using h x z hf hg

/-- Symmetry equivalence for `Function.MetricCompatible`. -/
theorem metricCompatible_comm {f g : X → X} : MetricCompatible f g ↔ MetricCompatible g f :=
  ⟨MetricCompatible.symm, MetricCompatible.symm⟩

/-- Every self-map on a pseudometric space is compatible with itself. -/
theorem metricCompatible_self (f : X → X) : MetricCompatible f f := by
  intro x z _ _
  simp

/-- The identity map is compatible on the left with every self-map. -/
theorem metricCompatible_id_left (f : X → X) : MetricCompatible id f := by
  intro x z _ _
  simp

/-- The identity map is compatible on the right with every self-map. -/
theorem metricCompatible_id_right (f : X → X) : MetricCompatible f id := by
  intro x z _ _
  simp

/-- Every commuting pair of self-maps on a pseudometric space is compatible. -/
theorem Commute.metricCompatible {f g : X → X} (h : Function.Commute f g) :
    MetricCompatible f g := by
  intro x z _ _
  simp [h _]

/-- On a metric space, every compatible pair of self-maps is weakly compatible. -/
theorem MetricCompatible.weaklyCompatible {Y : Type*} [MetricSpace Y] {f g : Y → Y}
    (h : MetricCompatible f g) : WeaklyCompatible f g := by
  intro y hy
  have hlim : Tendsto (fun _ : ℕ ↦ dist (f (g y)) (g (f y))) atTop (𝓝 0) :=
    h (fun _ ↦ y) (g y) (by simp [hy]) tendsto_const_nhds
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Sequential compatibility restricts to any common invariant subset. -/
theorem MetricCompatible.restrict {f g : X → X} (h : MetricCompatible f g) {s : Set X}
    (hf : Set.MapsTo f s s) (hg : Set.MapsTo g s s) :
    MetricCompatible (hf.restrict f s s) (hg.restrict g s s) := by
  intro x z hfx hgx
  have hfx' : Tendsto (fun n ↦ f (x n).val) atTop (𝓝 z.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hfx
  have hgx' : Tendsto (fun n ↦ g (x n).val) atTop (𝓝 z.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hgx
  simpa [Subtype.dist_eq] using h (fun n ↦ (x n).val) z.val hfx' hgx'

/-- If continuous self-maps $f, g$ on a metric space are compatible and $(f(x_n))$, $(g(x_n))$
both converge to $z$, then $f(z) = g(z)$. -/
theorem MetricCompatible.apply_eq_of_tendsto {Y : Type*} [MetricSpace Y] {f g : Y → Y}
    (hcompat : MetricCompatible f g) (hf : Continuous f) (hg : Continuous g) {x : ℕ → Y}
    {z : Y} (hfx : Tendsto (fun n ↦ f (x n)) atTop (𝓝 z))
    (hgx : Tendsto (fun n ↦ g (x n)) atTop (𝓝 z)) : f z = g z := by
  have hfg : Tendsto (fun n ↦ f (g (x n))) atTop (𝓝 (f z)) :=
    (hf.tendsto z).comp hgx
  have hgf : Tendsto (fun n ↦ g (f (x n))) atTop (𝓝 (g z)) :=
    (hg.tendsto z).comp hfx
  have hdist : Tendsto (fun n ↦ dist (f (g (x n))) (g (f (x n)))) atTop
      (𝓝 (dist (f z) (g z))) :=
    hfg.dist hgf
  exact dist_eq_zero.mp (tendsto_nhds_unique hdist (hcompat x z hfx hgx))

/-- Sequential compatibility is strictly weaker than global commutativity on $\mathbb{R}$. -/
theorem exists_metricCompatible_not_commute :
    ∃ f g : ℝ → ℝ, MetricCompatible f g ∧ ¬ Function.Commute f g := by
  let f : ℝ → ℝ := fun x ↦ x / (|x| + 1)
  let g : ℝ → ℝ := fun x ↦ 2 * x
  refine ⟨f, g, ?_, ?_⟩
  · intro x z hfx hgx
    have hx : Tendsto x atTop (𝓝 (z / 2)) := by
      simpa [g, div_eq_inv_mul] using hgx.const_mul (1 / 2 : ℝ)
    have hf_cont : Continuous f :=
      continuous_id.div (continuous_abs.add continuous_const) fun y ↦ by positivity
    have hfz : f (z / 2) = z := tendsto_nhds_unique ((hf_cont.tendsto (z / 2)).comp hx) hfx
    have hz0 : z = 0 := by
      by_contra hne
      have hdiv : (z / 2) / (|z / 2| + 1) = z := hfz
      have hne2 : z / 2 ≠ 0 := div_ne_zero hne two_ne_zero
      field_simp [hne2] at hdiv
      linarith [abs_nonneg (z / 2)]
    subst hz0
    simp only [zero_div] at hx
    have hg_cont : Continuous g := continuous_const.mul continuous_id
    have hfg0 : f (g 0) = 0 := by simp [f, g]
    have hgf0 : g (f 0) = 0 := by simp [f, g]
    have h1 : Tendsto (fun n ↦ f (g (x n))) atTop (𝓝 0) :=
      hfg0 ▸ ((hf_cont.comp hg_cont).tendsto 0).comp hx
    have h2 : Tendsto (fun n ↦ g (f (x n))) atTop (𝓝 0) :=
      hgf0 ▸ ((hg_cont.comp hf_cont).tendsto 0).comp hx
    simpa using h1.dist h2
  · intro hcomm
    have h1 := hcomm 1
    norm_num [f, g] at h1

/-- Weak compatibility does not imply sequential compatibility on $\mathbb{R}$. -/
theorem exists_weaklyCompatible_not_metricCompatible :
    ∃ f g : ℝ → ℝ, WeaklyCompatible f g ∧ ¬ MetricCompatible f g := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 2 else x
  refine ⟨f, g, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; norm_num [f, g] at hx
    · simp only [f, g, hx0, ↓reduceIte] at hx
      exact absurd hx.symm hx0
  · intro hcomp
    let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hx_ne : ∀ n : ℕ, x n ≠ 0 := fun n ↦ by positivity
    have hfx : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) := by
      have heq : (fun n ↦ f (x n)) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
        simp [f, hx_ne n]
      rw [heq]
      exact tendsto_const_nhds
    have hgx : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
      have heq : (fun n ↦ g (x n)) = x := funext fun n ↦ by
        simp [g, hx_ne n]
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hfg : (fun n ↦ dist (f (g (x n))) (g (f (x n)))) = fun _ ↦ (2 : ℝ) := funext fun n ↦ by
      have hgn : g (x n) = x n := by simp [g, hx_ne n]
      have hfn : f (x n) = 0 := by simp [f, hx_ne n]
      rw [hgn, hfn]
      simp [g, Real.dist_eq]
    have hlim := hcomp x 0 hfx hgx
    rw [hfg] at hlim
    norm_num at hlim

end MetricCompatible

end Function

section JungckContraction

open Filter Function Set
open scoped Topology

/-- A self-mapping $f : X \to X$ on a pseudometric space is a *Jungck $g$-contraction* with
constant $q \in (0, 1)$ with respect to $g : X \to X$ if $f(X) \subseteq g(X)$ and
$d(f x, f y) \le q \, d(g x, g y)$ for all $x, y \in X$. -/
def IsJungckContraction {X : Type*} [PseudoMetricSpace X] (q : ℝ) (f g : X → X) : Prop :=
  range f ⊆ range g ∧ 0 < q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist (g x) (g y)

/-- Unfolding identity for `IsJungckContraction q f g`. -/
lemma isJungckContraction_def {X : Type*} [PseudoMetricSpace X] (q : ℝ) (f g : X → X) :
    IsJungckContraction q f g =
      (range f ⊆ range g ∧ 0 < q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist (g x) (g y)) :=
  rfl

/-- Unfolding characterization of `IsJungckContraction q f g`. -/
@[simp, grind =]
lemma isJungckContraction_iff {X : Type*} [PseudoMetricSpace X] {q : ℝ} {f g : X → X} :
    IsJungckContraction q f g ↔
      range f ⊆ range g ∧ 0 < q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist (g x) (g y) :=
  Iff.rfl

namespace IsJungckContraction

variable {X : Type*} [PseudoMetricSpace X] {q : ℝ} {f g : X → X}

/-- Range containment $f(X) \subseteq g(X)$ for a Jungck $g$-contraction. -/
lemma range_subset (h : IsJungckContraction q f g) : range f ⊆ range g :=
  h.1

/-- Positivity of the contraction constant $q > 0$. -/
lemma pos (h : IsJungckContraction q f g) : 0 < q :=
  h.2.1

/-- Strict sub-unit bound $q < 1$. -/
lemma lt_one (h : IsJungckContraction q f g) : q < 1 :=
  h.2.2.1

/-- Contractive distance inequality $d(f x, f y) \le q \, d(g x, g y)$. -/
lemma dist_le (h : IsJungckContraction q f g) (x y : X) :
    dist (f x) (f y) ≤ q * dist (g x) (g y) :=
  h.2.2.2 x y

/-- Existence of a Jungck iteration sequence $(x_n)_{n \ge 0}$ with $f(x_n) = g(x_{n+1})$. -/
theorem exists_iter_eq [Nonempty X] (h : IsJungckContraction q f g) :
    ∃ x : ℕ → X, ∀ n, f (x n) = g (x (n + 1)) := by
  classical
  have hstep : ∀ u : X, ∃ v : X, f u = g v := fun u ↦ by
    obtain ⟨v, hv⟩ := h.range_subset (mem_range_self u)
    exact ⟨v, hv.symm⟩
  choose next hnext using hstep
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Nat.rec x₀ (fun _ u ↦ next u), fun n ↦ hnext _⟩

/-- Along any sequence $(x_n)_{n \ge 0}$ with $f(x_n) = g(x_{n+1})$, both $(g(x_n))_{n \ge 0}$
and $(f(x_n))_{n \ge 0}$ are Cauchy sequences. -/
theorem cauchySeq_comp_of_eq (h : IsJungckContraction q f g) {x : ℕ → X}
    (hx : ∀ n, f (x n) = g (x (n + 1))) :
    CauchySeq (fun n ↦ g (x n)) ∧ CauchySeq (fun n ↦ f (x n)) := by
  have hstep : ∀ n, dist (g (x n)) (g (x (n + 1))) ≤ dist (g (x 0)) (g (x 1)) * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [← hx k, ← hx (k + 1)]
      calc dist (f (x k)) (f (x (k + 1)))
          ≤ q * dist (g (x k)) (g (x (k + 1))) := h.dist_le (x k) (x (k + 1))
        _ ≤ q * (dist (g (x 0)) (g (x 1)) * q ^ k) :=
            mul_le_mul_of_nonneg_left ih h.pos.le
        _ = dist (g (x 0)) (g (x 1)) * q ^ (k + 1) := by ring
  have hg_cauchy : CauchySeq (fun n ↦ g (x n)) :=
    cauchySeq_of_le_geometric q (dist (g (x 0)) (g (x 1))) h.lt_one hstep
  have hf_cauchy : CauchySeq (fun n ↦ f (x n)) := by
    have heq : (fun n ↦ f (x n)) = fun n ↦ g (x (n + 1)) := funext hx
    rw [heq]
    exact hg_cauchy.comp_tendsto (tendsto_add_atTop_nat 1)
  exact ⟨hg_cauchy, hf_cauchy⟩

/-- On a metric space, a Jungck $g$-contraction admits at most one common fixed point. -/
theorem eq_of_commonFixedPt {Y : Type*} [MetricSpace Y] {q : ℝ} {f g : Y → Y}
    (h : IsJungckContraction q f g) {u v : Y} (hu : f u = u ∧ g u = u)
    (hv : f v = v ∧ g v = v) : u = v := by
  have hle : dist u v ≤ q * dist u v := by
    calc dist u v = dist (f u) (f v) := by rw [hu.1, hv.1]
      _ ≤ q * dist (g u) (g v) := h.dist_le u v
      _ = q * dist u v := by rw [hu.2, hv.2]
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := u) (y := v), h.lt_one])

/-- **Jungck's Common Fixed-Point Theorem**: on a nonempty complete metric space, if $f$ and $g$
are continuous, compatible, and $f$ is a Jungck $g$-contraction with constant $q \in (0, 1)$, then
$f$ and $g$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {q : ℝ} {f g : Y → Y} (h : IsJungckContraction q f g) (hf : Continuous f)
    (hg : Continuous g) (hcompat : MetricCompatible f g) :
    ∃! z : Y, f z = z ∧ g z = z := by
  obtain ⟨x, hx⟩ := h.exists_iter_eq
  obtain ⟨hg_cauchy, _⟩ := h.cauchySeq_comp_of_eq hx
  obtain ⟨z, hgz⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  have hfz : Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) := by
    have heq : (fun n ↦ f (x n)) = fun n ↦ g (x (n + 1)) := funext hx
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hgz
  have hfg_eq : f z = g z := hcompat.apply_eq_of_tendsto hf hg hfz hgz
  have hle : dist (f z) z ≤ q * dist (f z) z := by
    have h1 : Tendsto (fun n ↦ dist (f z) (f (x n))) atTop (𝓝 (dist (f z) z)) :=
      tendsto_const_nhds.dist hfz
    have h2 : Tendsto (fun n ↦ q * dist (g z) (g (x n))) atTop (𝓝 (q * dist (g z) z)) :=
      (tendsto_const_nhds.dist hgz).const_mul q
    have hle' := le_of_tendsto_of_tendsto' h1 h2 fun n ↦ h.dist_le z (x n)
    rwa [← hfg_eq] at hle'
  have hzero : dist (f z) z = 0 := by
    nlinarith [dist_nonneg (x := f z) (y := z), h.lt_one]
  have hfz_eq : f z = z := dist_eq_zero.mp hzero
  have hgz_eq : g z = z := hfg_eq.symm.trans hfz_eq
  exact ⟨z, ⟨hfz_eq, hgz_eq⟩, fun w hw ↦ h.eq_of_commonFixedPt hw ⟨hfz_eq, hgz_eq⟩⟩

end IsJungckContraction

/-- With respect to `id`, `IsJungckContraction q f id` reduces to the Lipschitz contraction
condition with constant $q \in (0, 1)$. -/
theorem isJungckContraction_id_iff {X : Type*} [PseudoMetricSpace X] {q : ℝ} {f : X → X} :
    IsJungckContraction q f id ↔ 0 < q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist x y := by
  simp [isJungckContraction_iff]

/-- Positive witness: $f(x) = x / 4$ is a Jungck $g$-contraction with $q = 1 / 2$ relative to
$g(x) = x / 2$ on $\mathbb{R}$. -/
theorem isJungckContraction_div_four_div_two :
    IsJungckContraction (1 / 2) (fun x : ℝ ↦ x / 4) (fun x : ℝ ↦ x / 2) := by
  refine isJungckContraction_iff.mpr ⟨?_, by norm_num, by norm_num, fun x y ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x / 2, by ring⟩
  · simp only [Real.dist_eq]
    have hsub : x / 4 - y / 4 = (1 / 2) * (x / 2 - y / 2) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Negative witness: `id` on $\mathbb{R}$ is not a Jungck `id`-contraction for any $q$. -/
theorem not_isJungckContraction_id (q : ℝ) :
    ¬ IsJungckContraction q (id : ℝ → ℝ) id := by
  intro h
  have hle := h.dist_le 0 1
  simp at hle
  linarith [h.lt_one]

end JungckContraction
