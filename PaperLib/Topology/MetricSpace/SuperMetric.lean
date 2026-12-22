/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Super-Metric Spaces, Sequential Convergence, and Picard Operators

This module develops the foundational theory of Karapınar–Khojasteh super-metric spaces $(X, d, s)$
with scaling constant $s \ge 1$, uniform super-metrics, sequential convergence, Cauchy sequences,
completeness, Picard operators, metric and power-rescaled metric bridges, and the canonical
Karapınar–Khojasteh non-metric super-metric space on $[0, 1]$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SuperMetric.IsSuperMetric`, `PaperLib.SuperMetric.IsUniformSuperMetric`,
  `PaperLib.SuperMetric.SuperMetricSpace`: super-metrics with scaling constant $s \ge 1$, uniform
  super-metrics (allowing a moving target sequence), and bundled super-metric spaces.
- `PaperLib.SuperMetric.ConvergesTo`, `PaperLib.SuperMetric.IsCauchySeq`,
  `PaperLib.SuperMetric.IsComplete`, `PaperLib.SuperMetric.IsPicardOperator`: sequential
  convergence, tail-supremum Cauchy sequences, completeness, and Picard operators with respect to
  a distance function $d$.
- `PaperLib.SuperMetric.rpowDist`: power-rescaled metric distance
  $d_p(x, y) = \mathrm{dist}(x, y)^p$.
- `PaperLib.SuperMetric.karapinarKhojastehDist`: Karapınar–Khojasteh's non-metric super-metric
  distance on $[0, 1]$ ($s = 4$).

## Main results

- `PaperLib.SuperMetric.IsSuperMetric.mono_const`,
  `PaperLib.SuperMetric.IsSuperMetric.tendsto_right_of_tendsto_zero`,
  `PaperLib.SuperMetric.IsUniformSuperMetric.tendsto_zero_of_tendsto_zero`: monotonicity in $s$ and
  asymptotic limit transfer.
- `PaperLib.SuperMetric.ConvergesTo.shift`,
  `PaperLib.SuperMetric.IsSuperMetric.convergesTo_const`,
  `PaperLib.SuperMetric.IsSuperMetric.convergesTo_unique`,
  `PaperLib.SuperMetric.IsSuperMetric.isCauchySeq_iff_forall_lt`,
  `PaperLib.SuperMetric.IsSuperMetric.isCauchySeq_of_triangle_bound`: shift invariance, uniqueness
  of sequential limits, and Cauchy criteria.
- `PaperLib.SuperMetric.isUniformSuperMetric_dist`, `PaperLib.SuperMetric.convergesTo_dist_iff`,
  `PaperLib.SuperMetric.isCauchySeq_dist_iff`, `PaperLib.SuperMetric.isComplete_dist_iff`,
  `PaperLib.SuperMetric.isUniformSuperMetric_rpowDist`, `PaperLib.SuperMetric.isComplete_rpowDist`:
  bridges from metric spaces ($s = 1$) and power-rescaled metrics ($p \ge 1$, $s = 2^{p - 1}$).
- `PaperLib.SuperMetric.isSuperMetric_karapinarKhojastehDist`,
  `PaperLib.SuperMetric.not_triangle_karapinarKhojastehDist`: proof that Karapınar–Khojasteh's
  distance on $[0, 1]$ is a super-metric with $s = 4$ violating the triangle inequality.

## References

- E. Karapınar and F. Khojasteh, *Super metric spaces*, Filomat **36** (2022), no. 16, 545–555,
  doi:10.2298/fil2210545k.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
* Irom Shashikanta Singh, Yumnam Mahendra Singh, *$F$-Contraction with an Auxiliary Function and
  Its Application to Terrain-Following Airplane Navigation*, arXiv:2603.10556 (2026) (source
  licensed under CC BY 4.0).

## Tags

super-metric space, uniform super-metric, sequential convergence, Cauchy sequence, Picard operator,
Karapinar-Khojasteh distance
-/

public section

open Filter Function Set
open scoped Topology

namespace PaperLib.SuperMetric

/-! ### Super-Metrics and Uniform Super-Metrics -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *super-metric* with constant $s \ge 1$ if it
is nonnegative, vanishes iff its arguments coincide, is symmetric, and satisfies the asymptotic
super-metric triangle inequality at every fixed anchor $\zeta \in X$. -/
@[expose]
def IsSuperMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ (ζ : X) (x y : ℕ → X),
      Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) ζ) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (y n) ζ) ∧
        limsup (fun n ↦ d (y n) ζ) atTop ≤ s * limsup (fun n ↦ d (x n) ζ) atTop

/-- Unfolding characterization of `PaperLib.SuperMetric.IsSuperMetric`. -/
@[grind =]
lemma isSuperMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsSuperMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ (ζ : X) (x y : ℕ → X),
          Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0) →
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) ζ) →
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (y n) ζ) ∧
            limsup (fun n ↦ d (y n) ζ) atTop ≤ s * limsup (fun n ↦ d (x n) ζ) atTop :=
  Iff.rfl

/-- A super-metric $d$ with constant $s \ge 1$ is *uniform* if the asymptotic super-metric
triangle inequality holds along arbitrary moving anchor sequences $(z_n)$. -/
@[expose]
def IsUniformSuperMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  IsSuperMetric s d ∧
    ∀ x y z : ℕ → X,
      Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (z n)) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (y n) (z n)) ∧
        limsup (fun n ↦ d (y n) (z n)) atTop ≤ s * limsup (fun n ↦ d (x n) (z n)) atTop

/-- Unfolding characterization of `PaperLib.SuperMetric.IsUniformSuperMetric`. -/
@[grind =]
lemma isUniformSuperMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsUniformSuperMetric s d ↔
      IsSuperMetric s d ∧
        ∀ x y z : ℕ → X,
          Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0) →
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (z n)) →
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (y n) (z n)) ∧
            limsup (fun n ↦ d (y n) (z n)) atTop ≤ s * limsup (fun n ↦ d (x n) (z n)) atTop :=
  Iff.rfl

/-- A bundled super-metric space $(X, d, s)$. -/
@[ext]
structure SuperMetricSpace (X : Type*) where
  /-- The distance function on $X$. -/
  dist : X → X → ℝ
  /-- The scaling constant $s \ge 1$. -/
  coeff : ℝ
  /-- Proof that `dist` is a super-metric with constant `coeff`. -/
  isSuperMetric : IsSuperMetric coeff dist

/-- The scaling constant $s$ of a super-metric satisfies $1 \le s$. -/
lemma IsSuperMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) : 1 ≤ s := hd.1

/-- The scaling constant $s$ of a super-metric is strictly positive. -/
lemma IsSuperMetric.pos {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) : 0 < s :=
  zero_lt_one.trans_le hd.1

/-- Every super-metric takes nonnegative values. -/
lemma IsSuperMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) (x y : X) :
    0 ≤ d x y := hd.2.1 x y

/-- A super-metric vanishes if and only if its arguments coincide. -/
lemma IsSuperMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any super-metric space. -/
lemma IsSuperMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) (x : X) :
    d x x = 0 := (hd.eq_zero_iff).mpr rfl

/-- Distinct points in a super-metric space have strictly positive distance. -/
lemma IsSuperMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- Symmetry of a super-metric. -/
lemma IsSuperMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d) (x y : X) :
    d x y = d y x := hd.2.2.2.1 x y

/-- Every uniform super-metric is a super-metric. -/
lemma IsUniformSuperMetric.isSuperMetric {s : ℝ} {d : X → X → ℝ}
    (hd : IsUniformSuperMetric s d) : IsSuperMetric s d := hd.1

private lemma isCoboundedUnder_le_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  ⟨0, fun _ ha ↦ by
    obtain ⟨n, hn⟩ := eventually_atTop.mp ha
    exact (hu n).trans (hn n le_rfl)⟩

private lemma isBoundedUnder_ge_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hu n⟩⟩

private lemma nonneg_limsup_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) : 0 ≤ limsup u atTop :=
  have hle : 0 ≤ liminf u atTop :=
    le_liminf_of_le (hf := hbdd.isCoboundedUnder_ge) (h := eventually_atTop.mpr ⟨0, fun n _ ↦ hu n⟩)
  hle.trans (liminf_le_limsup hbdd (isBoundedUnder_ge_of_nonneg hu))

private lemma tendsto_zero_of_limsup_nonpos {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (hlim : limsup u atTop ≤ 0) :
    Tendsto u atTop (𝓝 0) := by
  have hge := isBoundedUnder_ge_of_nonneg hu
  have hle_liminf : 0 ≤ liminf u atTop :=
    le_liminf_of_le (hf := hbdd.isCoboundedUnder_ge) (h := eventually_atTop.mpr ⟨0, fun n _ ↦ hu n⟩)
  have hliminf_le : liminf u atTop ≤ limsup u atTop := liminf_le_limsup hbdd hge
  have hliminf_eq : liminf u atTop = 0 :=
    le_antisymm (hliminf_le.trans hlim) hle_liminf
  have hlimsup_eq : limsup u atTop = 0 :=
    le_antisymm hlim (hle_liminf.trans hliminf_le)
  exact tendsto_of_liminf_eq_limsup hliminf_eq hlimsup_eq hbdd hge

private lemma limsup_le_mul_of_eventually_add {u v w : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hv0 : ∀ n, 0 ≤ v n) (hbdd_u : IsBoundedUnder (· ≤ ·) atTop u)
    (hw0 : Tendsto w atTop (𝓝 0))
    (hev : ∀ᶠ n in atTop, v n ≤ s * u n + w n) :
    IsBoundedUnder (· ≤ ·) atTop v ∧ limsup v atTop ≤ s * limsup u atTop := by
  obtain ⟨B, hB⟩ := hbdd_u
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hw0.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  have hbdd_v : IsBoundedUnder (· ≤ ·) atTop v := by
    refine ⟨s * B + 1, eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    calc v n ≤ s * u n + w n := hN₂ n hn2
      _ ≤ s * B + 1 := add_le_add (mul_le_mul_of_nonneg_left (hN₀ n hn0) hs.le) (hN₁ n hn1).le
  refine ⟨hbdd_v, ?_⟩
  rw [limsup_eq, ← div_le_iff₀' hs]
  refine le_csInf ⟨B, hB⟩ fun a ha ↦ ?_
  rw [div_le_iff₀' hs]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_nonneg hv0) ?_
  filter_upwards [hev, ha, hw0.eventually (gt_mem_nhds hε)] with n h1 h2 h3
  calc v n ≤ s * u n + w n := h1
    _ ≤ s * a + ε := add_le_add (mul_le_mul_of_nonneg_left h2 hs.le) h3.le

/-- Monotonicity of `IsSuperMetric` in the scaling constant $s$. -/
theorem IsSuperMetric.mono_const {s s' : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d)
    (hss' : s ≤ s') : IsSuperMetric s' d := by
  refine ⟨hd.1.trans hss', hd.2.1, hd.2.2.1, hd.2.2.2.1, fun ζ x y hxy hbdd ↦ ?_⟩
  obtain ⟨hbdd_y, hlim⟩ := hd.2.2.2.2 ζ x y hxy hbdd
  refine ⟨hbdd_y, hlim.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hss'
    (nonneg_limsup_of_nonneg (fun n ↦ hd.nonneg (x n) ζ) hbdd)

/-- If $d(x_n, y_n) \to 0$ and $d(x_n, \zeta) \to 0$, then $d(y_n, \zeta) \to 0$. -/
theorem IsSuperMetric.tendsto_right_of_tendsto_zero {s : ℝ} {d : X → X → ℝ}
    (hd : IsSuperMetric s d) {ζ : X} {x y : ℕ → X}
    (hxy : Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0))
    (hxζ : Tendsto (fun n ↦ d (x n) ζ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ d (y n) ζ) atTop (𝓝 0) := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) ζ) :=
    hxζ.isBoundedUnder_le
  obtain ⟨hbdd_y, hlim⟩ := hd.2.2.2.2 ζ x y hxy hbdd
  rw [hxζ.limsup_eq, mul_zero] at hlim
  exact tendsto_zero_of_limsup_nonpos (fun n ↦ hd.nonneg (y n) ζ) hbdd_y hlim

/-- In a uniform super-metric space, $d(x_n, y_n) \to 0$ and $d(x_n, z_n) \to 0$ imply
$d(y_n, z_n) \to 0$. -/
theorem IsUniformSuperMetric.tendsto_zero_of_tendsto_zero {s : ℝ} {d : X → X → ℝ}
    (hd : IsUniformSuperMetric s d) {x y z : ℕ → X}
    (hxy : Tendsto (fun n ↦ d (x n) (y n)) atTop (𝓝 0))
    (hxz : Tendsto (fun n ↦ d (x n) (z n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ d (y n) (z n)) atTop (𝓝 0) := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (z n)) :=
    hxz.isBoundedUnder_le
  obtain ⟨hbdd_y, hlim⟩ := hd.2 x y z hxy hbdd
  rw [hxz.limsup_eq, mul_zero] at hlim
  exact tendsto_zero_of_limsup_nonpos (fun n ↦ hd.1.nonneg (y n) (z n)) hbdd_y hlim

end Definition

/-! ### Sequential Convergence, Cauchy Sequences, Completeness, and Picard Operators -/

section Sequences

variable {X : Type*}

/-- Sequential convergence $x_n \to l$ with respect to a distance function $d$:
$\lim_{n \to \infty} d(x_n, l) = 0$. -/
@[expose]
def ConvergesTo (d : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ d (x n) l) atTop (𝓝 0)

/-- Unfolding characterization of `PaperLib.SuperMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {d : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo d x l ↔ Tendsto (fun n ↦ d (x n) l) atTop (𝓝 0) :=
  Iff.rfl

/-- Shifting a convergent sequence by $k$ steps preserves convergence to the same limit. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ConvergesTo d x l) (k : ℕ) : ConvergesTo d (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- A sequence $(x_n)$ is Cauchy with respect to $d$ if each tail set $\{d(x_n, x_p) : p > n\}$
is bounded above and $\lim_{n \to \infty} \sup \{d(x_n, x_p) : p > n\} = 0$. -/
@[expose]
def IsCauchySeq (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  (∀ n : ℕ, BddAbove {r : ℝ | ∃ p > n, d (x n) (x p) = r}) ∧
    Tendsto (fun n : ℕ ↦ sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r}) atTop (𝓝 0)

/-- Unfolding characterization of `PaperLib.SuperMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {d : X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq d x ↔
      (∀ n : ℕ, BddAbove {r : ℝ | ∃ p > n, d (x n) (x p) = r}) ∧
        Tendsto (fun n : ℕ ↦ sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r}) atTop (𝓝 0) := Iff.rfl

/-- A super-metric $d$ is complete if every $d$-Cauchy sequence converges in $X$. -/
@[expose]
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l

/-- Unfolding characterization of `PaperLib.SuperMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is a *Picard operator* with respect to $d$ if $T$ admits a
unique fixed point $u \in X$ and every Picard orbit $(T^n x_0)$ converges to $u$. -/
@[expose]
def IsPicardOperator (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃! u : X, IsFixedPt T u ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) u

/-- Unfolding characterization of `PaperLib.SuperMetric.IsPicardOperator`. -/
@[grind =]
lemma isPicardOperator_iff {d : X → X → ℝ} {T : X → X} :
    IsPicardOperator d T ↔
      ∃! u : X, IsFixedPt T u ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) u :=
  Iff.rfl

/-- Every constant sequence converges to its constant value in a super-metric space. -/
theorem IsSuperMetric.convergesTo_const {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d)
    (c : X) : ConvergesTo d (fun _ ↦ c) c := by
  simp only [convergesTo_iff, hd.self]
  exact tendsto_const_nhds

/-- Uniqueness of sequential limits in a super-metric space. -/
theorem IsSuperMetric.convergesTo_unique {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesTo d x l₁) (hl₂ : ConvergesTo d x l₂) :
    l₁ = l₂ := by
  have hconst : Tendsto (fun _ : ℕ ↦ d l₁ l₂) atTop (𝓝 0) :=
    hd.tendsto_right_of_tendsto_zero hl₁ hl₂
  exact hd.eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Equivalence between the tail-supremum Cauchy condition and the standard $\varepsilon$-$N$
Cauchy condition (with bounded tails) in a super-metric space. -/
theorem IsSuperMetric.isCauchySeq_iff_forall_lt {s : ℝ} {d : X → X → ℝ} (hd : IsSuperMetric s d)
    {x : ℕ → X} :
    IsCauchySeq d x ↔
      (∀ n : ℕ, BddAbove {r : ℝ | ∃ p > n, d (x n) (x p) = r}) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε := by
  refine ⟨fun ⟨hbdd, htend⟩ ↦ ⟨hbdd, fun ε hε ↦ ?_⟩, fun ⟨hbdd, hεN⟩ ↦ ⟨hbdd, ?_⟩⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hle : d (x m) (x n) ≤ sSup {r : ℝ | ∃ p > m, d (x m) (x p) = r} :=
        le_csSup (hbdd m) ⟨n, hlt, rfl⟩
      have hsup : sSup {r : ℝ | ∃ p > m, d (x m) (x p) = r} < ε := by
        have hdist := hN m hm
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans_lt hdist
      exact hle.trans_lt hsup
    · simpa [hd.self] using hε
    · rw [hd.symm]
      have hle : d (x n) (x m) ≤ sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r} :=
        le_csSup (hbdd n) ⟨m, hgt, rfl⟩
      have hsup : sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r} < ε := by
        have hdist := hN n hn
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans_lt hdist
      exact hle.trans_lt hsup
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hεN (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hne : {r : ℝ | ∃ p > n, d (x n) (x p) = r}.Nonempty :=
      ⟨d (x n) (x (n + 1)), n + 1, Nat.lt_succ_self n, rfl⟩
    have hnonneg : 0 ≤ sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r} :=
      (hd.nonneg (x n) (x (n + 1))).trans (le_csSup (hbdd n) ⟨n + 1, Nat.lt_succ_self n, rfl⟩)
    have hle : sSup {r : ℝ | ∃ p > n, d (x n) (x p) = r} ≤ ε / 2 :=
      csSup_le hne fun _ ⟨p, hp, hr⟩ ↦ hr ▸ (hN n hn p (hn.trans hp.le)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)

/-- Constructor for `IsCauchySeq` in spaces satisfying a weak $b$-metric triangle bound
$d(x, y) \le C (d(x, z) + d(z, y))$. -/
theorem IsSuperMetric.isCauchySeq_of_triangle_bound {s C : ℝ} {d : X → X → ℝ}
    (hd : IsSuperMetric s d) (hC : 0 ≤ C)
    (htri : ∀ a b c : X, d a b ≤ C * (d a c + d c b)) {x : ℕ → X}
    (hεN : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε) :
    IsCauchySeq d x := by
  rw [hd.isCauchySeq_iff_forall_lt]
  refine ⟨fun n ↦ ?_, hεN⟩
  obtain ⟨N, hN⟩ := hεN 1 zero_lt_one
  let M := max N (n + 1)
  let S := (Finset.Icc (n + 1) M).image (fun p ↦ d (x n) (x p))
  have hSne : S.Nonempty := ⟨d (x n) (x (n + 1)),
    Finset.mem_image.mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩, rfl⟩⟩
  refine ⟨max (S.max' hSne) (C * (d (x n) (x N) + 1)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases hpM : p ≤ M
  · exact (Finset.le_max' S _ (Finset.mem_image.mpr
      ⟨p, Finset.mem_Icc.mpr ⟨hp, hpM⟩, rfl⟩)).trans (le_max_left _ _)
  · push Not at hpM
    have hpN : N ≤ p := (le_max_left N (n + 1)).trans hpM.le
    have hp1 : d (x N) (x p) ≤ 1 := (hN N le_rfl p hpN).le
    calc d (x n) (x p) ≤ C * (d (x n) (x N) + d (x N) (x p)) := htri _ _ _
      _ ≤ C * (d (x n) (x N) + 1) := mul_le_mul_of_nonneg_left (add_le_add_right hp1 _) hC
      _ ≤ max (S.max' hSne) (C * (d (x n) (x N) + 1)) := le_max_right _ _

end Sequences

/-! ### Metric Spaces and Power-Rescaled Metrics -/

section MetricBridges

variable {X : Type*}

/-- Every metric space is a uniform super-metric space with scaling constant $s = 1$. -/
theorem isUniformSuperMetric_dist [MetricSpace X] :
    IsUniformSuperMetric 1 (dist : X → X → ℝ) := by
  have hunif : ∀ x y z : ℕ → X,
      Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (x n) (z n)) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (y n) (z n)) ∧
        limsup (fun n ↦ dist (y n) (z n)) atTop ≤
          1 * limsup (fun n ↦ dist (x n) (z n)) atTop := by
    intro x y z hxy hbdd
    refine limsup_le_mul_of_eventually_add zero_lt_one (fun _ ↦ dist_nonneg) hbdd hxy
      (Eventually.of_forall fun n ↦ ?_)
    calc dist (y n) (z n) ≤ dist (y n) (x n) + dist (x n) (z n) := dist_triangle _ _ _
      _ = 1 * dist (x n) (z n) + dist (x n) (y n) := by
          rw [dist_comm (y n) (x n), one_mul, add_comm]
  refine ⟨⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun x y ↦ dist_comm x y,
    fun ζ x y hxy hbdd ↦ hunif x y (fun _ ↦ ζ) hxy hbdd⟩, hunif⟩

/-- Every metric space is a super-metric space with scaling constant $s = 1$. -/
theorem isSuperMetric_dist [MetricSpace X] : IsSuperMetric 1 (dist : X → X → ℝ) :=
  isUniformSuperMetric_dist.1

/-- Sequential convergence with respect to `dist` coincides with topological convergence. -/
theorem convergesTo_dist_iff [MetricSpace X] {x : ℕ → X} {l : X} :
    ConvergesTo (dist : X → X → ℝ) x l ↔ Tendsto x atTop (𝓝 l) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- Super-metric Cauchyness with respect to `dist` coincides with metric `CauchySeq`. -/
theorem isCauchySeq_dist_iff [MetricSpace X] {x : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) x ↔ CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  exact ⟨fun h ↦ (isSuperMetric_dist.isCauchySeq_iff_forall_lt.mp h).2,
    fun h ↦ isSuperMetric_dist.isCauchySeq_of_triangle_bound zero_le_one
      (fun a b c ↦ by simpa only [one_mul] using dist_triangle a c b) h⟩

/-- Super-metric completeness with respect to `dist` coincides with `CompleteSpace`. -/
theorem isComplete_dist_iff [MetricSpace X] :
    IsComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  simp only [isComplete_iff, isCauchySeq_dist_iff, convergesTo_dist_iff]
  exact ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto h,
    fun _ x hx ↦ cauchySeq_tendsto_of_complete hx⟩

/-- Power-rescaled metric distance $d_p(x, y) = \mathrm{dist}(x, y)^p$ for $p \ge 1$. -/
@[expose]
noncomputable def rpowDist [PseudoMetricSpace X] (p : ℝ) (x y : X) : ℝ :=
  (dist x y) ^ p

/-- Pointwise evaluation of `PaperLib.SuperMetric.rpowDist`. -/
@[grind =]
lemma rpowDist_apply [PseudoMetricSpace X] (p : ℝ) (x y : X) :
    rpowDist p x y = (dist x y) ^ p := rfl

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
  have hmid := hconv.2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hmid
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hmul : (a + b) ^ p ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) :=
    (div_le_iff₀' h2p).mp hmid
  have hpow_sub : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
      sub_eq_add_neg]
  calc (a + b) ^ p
      ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := hmul
    _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow_sub]

/-- For every metric space and $p \ge 1$, $d_p(x, y) = \mathrm{dist}(x, y)^p$ is a uniform
super-metric with scaling constant $s = 2^{p - 1}$. -/
theorem isUniformSuperMetric_rpowDist [MetricSpace X] {p : ℝ} (hp : 1 ≤ p) :
    IsUniformSuperMetric ((2 : ℝ) ^ (p - 1)) (rpowDist (X := X) p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hs1 : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp)
  have hs_pos : 0 < (2 : ℝ) ^ (p - 1) := zero_lt_one.trans_le hs1
  have hunif : ∀ x y z : ℕ → X,
      Tendsto (fun n ↦ rpowDist p (x n) (y n)) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ rpowDist p (x n) (z n)) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ rpowDist p (y n) (z n)) ∧
        limsup (fun n ↦ rpowDist p (y n) (z n)) atTop ≤
          (2 : ℝ) ^ (p - 1) * limsup (fun n ↦ rpowDist p (x n) (z n)) atTop := by
    intro x y z hxy hbdd
    have hmul0 : Tendsto (fun n ↦ (2 : ℝ) ^ (p - 1) * rpowDist p (x n) (y n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hxy
    refine limsup_le_mul_of_eventually_add hs_pos
      (fun _ ↦ Real.rpow_nonneg dist_nonneg p) hbdd hmul0 (Eventually.of_forall fun n ↦ ?_)
    have htri : rpowDist p (y n) (z n) ≤
        (2 : ℝ) ^ (p - 1) * (rpowDist p (y n) (x n) + rpowDist p (x n) (z n)) := by
      simp only [rpowDist_apply]
      exact (Real.rpow_le_rpow dist_nonneg (dist_triangle _ _ _) hp_pos.le).trans
        (add_rpow_le_two_rpow_mul dist_nonneg dist_nonneg hp)
    calc rpowDist p (y n) (z n)
        ≤ (2 : ℝ) ^ (p - 1) * (rpowDist p (y n) (x n) + rpowDist p (x n) (z n)) := htri
      _ = (2 : ℝ) ^ (p - 1) * rpowDist p (x n) (z n) +
            (2 : ℝ) ^ (p - 1) * rpowDist p (x n) (y n) := by
          simp only [rpowDist_apply, dist_comm]; ring
  refine ⟨⟨hs1, fun _ _ ↦ Real.rpow_nonneg dist_nonneg p, fun x y ↦ ?_,
    fun x y ↦ by simp only [rpowDist_apply, dist_comm],
    fun ζ x y hxy hbdd ↦ hunif x y (fun _ ↦ ζ) hxy hbdd⟩, hunif⟩
  simp only [rpowDist_apply, Real.rpow_eq_zero dist_nonneg hp_pos.ne', dist_eq_zero]

/-- If $(X, \mathrm{dist})$ is a complete metric space and $p \ge 1$, then $d_p(x, y) =
\mathrm{dist}(x, y)^p$ is complete. -/
theorem isComplete_rpowDist [MetricSpace X] [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) :
    IsComplete (rpowDist (X := X) p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsm := (isUniformSuperMetric_rpowDist (X := X) hp).1
  intro x hx
  have hx' := (hsm.isCauchySeq_iff_forall_lt.mp hx).2
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx' (ε ^ p) (Real.rpow_pos_of_pos hε p)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    simp only [rpowDist_apply] at hlt
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp_pos).mp hlt
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, ?_⟩
  simp only [convergesTo_iff]
  have h0 : Tendsto (fun n ↦ dist (x n) l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hl
  simpa only [rpowDist_apply, Real.zero_rpow hp_pos.ne'] using
    h0.rpow_const (Or.inr hp_pos.le)

end MetricBridges

/-! ### Karapınar–Khojasteh Non-Metric Super-Metric Witness -/

section Witnesses

/-- Karapınar–Khojasteh's distance on $W = [0, 1]$: $0$ on the diagonal,
$\frac{x + y}{1 + x + y}$ when $x \ne y$ and $x, y > 0$, and $\max\{x / 2, y / 2\}$ when one
coordinate vanishes. -/
@[expose]
noncomputable def karapinarKhojastehDist (x y : Set.Icc (0 : ℝ) 1) : ℝ :=
  if x = y then 0
  else if x.val ≠ 0 ∧ y.val ≠ 0 then (x.val + y.val) / (1 + x.val + y.val)
  else max (x.val / 2) (y.val / 2)

private lemma karapinarKhojastehDist_nonneg (x y : Set.Icc (0 : ℝ) 1) :
    0 ≤ karapinarKhojastehDist x y := by
  unfold karapinarKhojastehDist
  split_ifs with h1 h2
  · exact le_rfl
  · have hx := x.property.1; have hy := y.property.1
    positivity
  · exact le_max_of_le_left (div_nonneg x.property.1 (by norm_num))

private lemma karapinarKhojastehDist_eq_zero_iff (x y : Set.Icc (0 : ℝ) 1) :
    karapinarKhojastehDist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [karapinarKhojastehDist, h]⟩
  by_contra hne
  unfold karapinarKhojastehDist at h0
  simp only [hne, ↓reduceIte] at h0
  split_ifs at h0 with h2
  · have hx : 0 < x.val := lt_of_le_of_ne x.property.1 (Ne.symm h2.1)
    have hy : 0 < y.val := lt_of_le_of_ne y.property.1 (Ne.symm h2.2)
    have hpos : 0 < (x.val + y.val) / (1 + x.val + y.val) := by positivity
    linarith
  · have hmax0 : max (x.val / 2) (y.val / 2) ≤ 0 := h0.le
    have hx0 : x.val = 0 := le_antisymm (by linarith [(le_max_left _ _).trans hmax0]) x.property.1
    have hy0 : y.val = 0 := le_antisymm (by linarith [(le_max_right _ _).trans hmax0]) y.property.1
    exact hne (Subtype.ext (hx0.trans hy0.symm))

private lemma karapinarKhojastehDist_symm (x y : Set.Icc (0 : ℝ) 1) :
    karapinarKhojastehDist x y = karapinarKhojastehDist y x := by
  unfold karapinarKhojastehDist
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals try rfl
  all_goals try (exfalso; tauto)
  · ring
  · exact max_comm _ _

private lemma karapinarKhojastehDist_eq_div {x y : Set.Icc (0 : ℝ) 1} (hxy : x ≠ y)
    (hx : 0 < x.val) (hy : 0 < y.val) :
    karapinarKhojastehDist x y = (x.val + y.val) / (1 + x.val + y.val) := by
  unfold karapinarKhojastehDist
  simp only [hxy, hx.ne', hy.ne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]

private lemma karapinarKhojastehDist_eq_half_of_zero_right {x z : Set.Icc (0 : ℝ) 1}
    (hz : z.val = 0) : karapinarKhojastehDist x z = x.val / 2 := by
  by_cases hxz : x = z
  · subst hxz
    simp [karapinarKhojastehDist, hz]
  · unfold karapinarKhojastehDist
    simp only [hxz, hz, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_div]
    exact max_eq_left (div_nonneg x.property.1 (by norm_num))

private lemma karapinarKhojastehDist_eq_half_of_zero_left {x z : Set.Icc (0 : ℝ) 1}
    (hx : x.val = 0) : karapinarKhojastehDist x z = z.val / 2 := by
  rw [karapinarKhojastehDist_symm, karapinarKhojastehDist_eq_half_of_zero_right hx]

private lemma kkDist_zero_bound {a b z : Set.Icc (0 : ℝ) 1} (hz : z.val = 0)
    (hab : karapinarKhojastehDist a b < 1 / 2) :
    karapinarKhojastehDist b z ≤
      max (4 * karapinarKhojastehDist a z) (karapinarKhojastehDist a b) := by
  by_cases hbz : b = z
  · rw [hbz, (karapinarKhojastehDist_eq_zero_iff z z).mpr rfl]
    exact le_max_of_le_left (mul_nonneg (by norm_num) (karapinarKhojastehDist_nonneg a z))
  by_cases haz : a = z
  · rw [haz, karapinarKhojastehDist_symm]
    exact le_max_right _ _
  have ha0 : 0 < a.val :=
    lt_of_le_of_ne a.property.1 fun h ↦ haz (Subtype.ext (h.symm.trans hz.symm))
  have hb0 : 0 < b.val :=
    lt_of_le_of_ne b.property.1 fun h ↦ hbz (Subtype.ext (h.symm.trans hz.symm))
  have hbz_val : karapinarKhojastehDist b z = b.val / 2 :=
    karapinarKhojastehDist_eq_half_of_zero_right hz
  have haz_val : karapinarKhojastehDist a z = a.val / 2 :=
    karapinarKhojastehDist_eq_half_of_zero_right hz
  by_cases hab_eq : a = b
  · rw [hbz_val, haz_val, hab_eq]
    exact le_max_of_le_left (by linarith [b.property.1])
  · have hab_val : karapinarKhojastehDist a b = (a.val + b.val) / (1 + a.val + b.val) :=
      karapinarKhojastehDist_eq_div hab_eq ha0 hb0
    rw [hab_val] at hab
    have hsum1 : a.val + b.val < 1 := by
      rw [div_lt_iff₀ (by positivity)] at hab; linarith
    refine le_max_of_le_right ?_
    rw [hbz_val, hab_val, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

private lemma kkDist_pos_bound {a b z : Set.Icc (0 : ℝ) 1} (hz : 0 < z.val)
    (hab : karapinarKhojastehDist a b < min (z.val / 2) (z.val / (1 + z.val))) :
    karapinarKhojastehDist b z ≤ 4 * karapinarKhojastehDist a z := by
  by_cases hbz : b = z
  · rw [hbz, (karapinarKhojastehDist_eq_zero_iff z z).mpr rfl]
    exact mul_nonneg (by norm_num) (karapinarKhojastehDist_nonneg a z)
  have haz : a ≠ z := by
    rintro rfl
    rw [karapinarKhojastehDist_symm] at hab
    by_cases hb0 : b.val = 0
    · rw [karapinarKhojastehDist_eq_half_of_zero_left hb0] at hab
      linarith [min_le_left (a.val / 2) (a.val / (1 + a.val))]
    · have hbpos : 0 < b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb0)
      rw [karapinarKhojastehDist_eq_div hbz hbpos hz] at hab
      have hlt : a.val / (1 + a.val) < (b.val + a.val) / (1 + b.val + a.val) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [min_le_right (a.val / 2) (a.val / (1 + a.val))]
  by_cases hab_eq : a = b
  · rw [hab_eq]; linarith [karapinarKhojastehDist_nonneg b z]
  by_cases ha0 : a.val = 0
  · have hb0 : 0 < b.val := lt_of_le_of_ne b.property.1 fun hb ↦
      hab_eq (Subtype.ext (ha0.trans hb))
    have hab_val : karapinarKhojastehDist a b = b.val / 2 :=
      karapinarKhojastehDist_eq_half_of_zero_left ha0
    have hbz_val : karapinarKhojastehDist b z = (b.val + z.val) / (1 + b.val + z.val) :=
      karapinarKhojastehDist_eq_div hbz hb0 hz
    have haz_val : karapinarKhojastehDist a z = z.val / 2 :=
      karapinarKhojastehDist_eq_half_of_zero_left ha0
    rw [hab_val] at hab
    have hbz_lt : b.val < z.val := by linarith [min_le_left (z.val / 2) (z.val / (1 + z.val))]
    rw [hbz_val, haz_val, div_le_iff₀ (by positivity)]
    nlinarith
  have ha_pos : 0 < a.val := lt_of_le_of_ne a.property.1 (Ne.symm ha0)
  have haz_val : karapinarKhojastehDist a z = (a.val + z.val) / (1 + a.val + z.val) :=
    karapinarKhojastehDist_eq_div haz ha_pos hz
  by_cases hb0 : b.val = 0
  · have hbz_val : karapinarKhojastehDist b z = z.val / 2 :=
      karapinarKhojastehDist_eq_half_of_zero_left hb0
    rw [hbz_val, haz_val]
    have hpos1 : (0 : ℝ) < 1 + a.val + z.val := by positivity
    rw [show 4 * ((a.val + z.val) / (1 + a.val + z.val)) =
      (4 * (a.val + z.val)) / (1 + a.val + z.val) by ring,
      div_le_div_iff₀ (by norm_num) hpos1]
    nlinarith [a.property.2, z.property.2]
  · have hb_pos : 0 < b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb0)
    have hbz_val : karapinarKhojastehDist b z = (b.val + z.val) / (1 + b.val + z.val) :=
      karapinarKhojastehDist_eq_div hbz hb_pos hz
    have hab_val : karapinarKhojastehDist a b = (a.val + b.val) / (1 + a.val + b.val) :=
      karapinarKhojastehDist_eq_div hab_eq ha_pos hb_pos
    rw [hab_val] at hab
    have hab_lt : (a.val + b.val) / (1 + a.val + b.val) < z.val / (1 + z.val) :=
      hab.trans_le (min_le_right _ _)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hab_lt
    rw [hbz_val, haz_val]
    have hpos1 : (0 : ℝ) < 1 + b.val + z.val := by positivity
    have hpos2 : (0 : ℝ) < 1 + a.val + z.val := by positivity
    rw [show 4 * ((a.val + z.val) / (1 + a.val + z.val)) =
      (4 * (a.val + z.val)) / (1 + a.val + z.val) by ring,
      div_le_div_iff₀ hpos1 hpos2]
    nlinarith [ha_pos, hb_pos, hz, a.property.2, b.property.2, z.property.2]

/-- Karapınar–Khojasteh's distance on $[0, 1]$ is a super-metric with scaling constant $s = 4$. -/
theorem isSuperMetric_karapinarKhojastehDist :
    IsSuperMetric 4 karapinarKhojastehDist := by
  refine ⟨by norm_num, karapinarKhojastehDist_nonneg, karapinarKhojastehDist_eq_zero_iff,
    karapinarKhojastehDist_symm, fun ζ x y hxy hbdd ↦ ?_⟩
  by_cases hζ : ζ.val = 0
  · refine limsup_le_mul_of_eventually_add (by norm_num)
      (fun n ↦ karapinarKhojastehDist_nonneg (y n) ζ) hbdd hxy ?_
    filter_upwards [hxy.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact (kkDist_zero_bound hζ hn).trans (max_le_add_of_nonneg
      (mul_nonneg (by norm_num) (karapinarKhojastehDist_nonneg _ _))
      (karapinarKhojastehDist_nonneg _ _))
  · have hζpos : 0 < ζ.val := lt_of_le_of_ne ζ.property.1 (Ne.symm hζ)
    have hε : 0 < min (ζ.val / 2) (ζ.val / (1 + ζ.val)) := lt_min (half_pos hζpos) (by positivity)
    refine limsup_le_mul_of_eventually_add (by norm_num)
      (fun n ↦ karapinarKhojastehDist_nonneg (y n) ζ) hbdd tendsto_const_nhds ?_
    filter_upwards [hxy.eventually (gt_mem_nhds hε)] with n hn
    rw [add_zero]
    exact kkDist_pos_bound hζpos hn

/-- Karapınar–Khojasteh's distance violates the ordinary triangle inequality at
$1/10$, $2/10$, and $0$. -/
theorem not_triangle_karapinarKhojastehDist :
    ∃ x y z : Set.Icc (0 : ℝ) 1,
      karapinarKhojastehDist x z + karapinarKhojastehDist z y <
        karapinarKhojastehDist x y := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨1 / 10, by norm_num, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨2 / 10, by norm_num, by norm_num⟩
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have haz : a ≠ z := by intro h; have := congrArg Subtype.val h; norm_num [a, z] at this
  have hzb : z ≠ b := by intro h; have := congrArg Subtype.val h; norm_num [z, b] at this
  have hab : a ≠ b := by intro h; have := congrArg Subtype.val h; norm_num [a, b] at this
  refine ⟨a, b, z, ?_⟩
  unfold karapinarKhojastehDist
  simp only [haz, hzb, hab, ↓reduceIte]
  norm_num [a, b, z]

private theorem exists_isSuperMetric : ∃ (s : ℝ) (d : ℝ → ℝ → ℝ), IsSuperMetric s d :=
  ⟨1, dist, isSuperMetric_dist⟩

private theorem exists_not_isSuperMetric : ∃ d : ℝ → ℝ → ℝ, ∀ s, ¬ IsSuperMetric s d :=
  ⟨fun _ _ ↦ 0, fun _ hd ↦ zero_ne_one (hd.eq_zero_iff.mp rfl)⟩

end Witnesses

end PaperLib.SuperMetric
