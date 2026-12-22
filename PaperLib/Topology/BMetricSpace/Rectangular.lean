module

public import PaperLib.Topology.BMetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Rectangular $b$-Metric Spaces, Metric Bridges, and Pathological Witnesses

This module develops the foundational theory of George–Radenović–Reshma–Shukla $b$-rectangular
metric spaces (also called rectangular $b$-metric spaces) $(X, d)$ with quadrilateral constant
$s \ge 1$, generalizing both Branciari's rectangular metric spaces ($s = 1$) and Bakhtin–Czerwik
$b$-metric spaces, under standard Lean axioms:

1. **$b$-Rectangular metrics and elementary API**: `RectangularBMetric.IsRectangularBMetric`,
   monotonicity in the quadrilateral constant $s$, and sequential $\varepsilon$-$N$ and Cauchy step
   interfaces reusing `BMetric.ConvergesTo`, `BMetric.IsCauchySeq`, and `BMetric.IsComplete`.
2. **Metric and $b$-metric bridges**: ordinary metric spaces (`s = 1`), the `s = 1`
   characterization, the embedding `BMetric.IsBMetric.isRectangularBMetric_sq` sending a $b$-metric
   with constant $s$ to a $b$-rectangular metric with constant $s^2$, and metric $s$-powers
   `dist x y ^ s` ($s \ge 1$) with constant $3^{s - 1}$ and completeness inheritance.
3. **Branciari and star witnesses**: `RectangularBMetric.BranciariPt` and
   `RectangularBMetric.branciariDist` (a complete $1$-rectangular metric failing the ordinary
   triangle inequality in which an injective sequence converges simultaneously to two distinct
   limits), together with `RectangularBMetric.StarPt` and `RectangularBMetric.starDist` (a
   $1$-rectangular non-metric space in which convergent injective rays fail to be Cauchy).

## Main declarations

- `RectangularBMetric.IsRectangularBMetric`, `RectangularBMetric.isRectangularBMetric_dist`,
  `RectangularBMetric.isRectangularBMetric_one_iff`,
  `BMetric.IsBMetric.isRectangularBMetric_sq`,
  `RectangularBMetric.rpow_dist_isRectangularBMetric`,
  `RectangularBMetric.rpow_dist_isComplete`,
  `RectangularBMetric.not_isRectangularBMetric_const_zero`.
- `RectangularBMetric.BranciariPt`, `RectangularBMetric.branciariDist`,
  `RectangularBMetric.isRectangularBMetric_one_branciariDist`,
  `RectangularBMetric.isComplete_branciariDist`,
  `RectangularBMetric.not_isBMetric_one_branciariDist`,
  `RectangularBMetric.convergesTo_branciariDist_false`,
  `RectangularBMetric.convergesTo_branciariDist_true`,
  `RectangularBMetric.exists_nonunique_limit_isRectangularBMetric`.
- `RectangularBMetric.StarPt`, `RectangularBMetric.starDist`,
  `RectangularBMetric.isRectangularBMetric_one_starDist`,
  `RectangularBMetric.not_isBMetric_one_starDist`,
  `RectangularBMetric.convergesTo_starDist_some`,
  `RectangularBMetric.not_isCauchySeq_starDist_some`.

## References

* Mohamed Rossafi, Abdelkarim Kari, *New fixed point theorems for $(\phi, F)-$contraction on
  rectangular b-metric spaces*, arXiv:2201.05689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace RectangularBMetric

/-! ### Rectangular $b$-Metrics and Elementary Properties -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *$b$-rectangular metric* (or *rectangular
$b$-metric*) with constant $s$ if $s \ge 1$, $d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d$ is
symmetric, and $d(x, y) \le s (d(x, u) + d(u, v) + d(v, y))$ holds for all $x, y \in X$ and all
distinct $u, v \in X \setminus \{x, y\}$. -/
def IsRectangularBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
      d x y ≤ s * (d x u + d u v + d v y)

/-- Definitional unfolding of `RectangularBMetric.IsRectangularBMetric`. -/
lemma isRectangularBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsRectangularBMetric s d =
      (1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y)) := rfl

/-- Unfolding characterization of `RectangularBMetric.IsRectangularBMetric`. -/
@[grind =]
lemma isRectangularBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y) := Iff.rfl

/-- The constant $s$ of a $b$-rectangular metric satisfies $1 \le s$. -/
lemma IsRectangularBMetric.one_le {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) : 1 ≤ s := hd.1

/-- The constant $s$ of a $b$-rectangular metric is strictly positive. -/
lemma IsRectangularBMetric.pos {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) : 0 < s :=
  zero_lt_one.trans_le hd.one_le

/-- The constant $s$ of a $b$-rectangular metric is nonnegative. -/
lemma IsRectangularBMetric.s_nonneg {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) : 0 ≤ s := hd.pos.le

/-- Every $b$-rectangular metric takes nonnegative values. -/
lemma IsRectangularBMetric.nonneg {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (x y : X) : 0 ≤ d x y :=
  hd.2.1 x y

/-- A $b$-rectangular metric vanishes if and only if its arguments are equal. -/
lemma IsRectangularBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any $b$-rectangular metric space. -/
lemma IsRectangularBMetric.self {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- Distinct points in a $b$-rectangular metric space have strictly positive distance. -/
lemma IsRectangularBMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : X} (hxy : x ≠ y) :
    0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- Symmetry of a $b$-rectangular metric. -/
lemma IsRectangularBMetric.symm {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (x y : X) : d x y = d y x :=
  hd.2.2.2.1 x y

/-- Relaxed quadrilateral inequality of a $b$-rectangular metric with constant $s$. -/
lemma IsRectangularBMetric.quadrilateral {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y u v : X}
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    d x y ≤ s * (d x u + d u v + d v y) :=
  hd.2.2.2.2 x y u v hux huy hvx hvy huv

/-- Monotonicity in the $b$-rectangular constant: if $d$ is a $b$-rectangular metric with constant
$s$ and $s \le s'$, then $d$ is also a $b$-rectangular metric with constant $s'$. -/
theorem IsRectangularBMetric.mono_const {s s' : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (hss' : s ≤ s') :
    IsRectangularBMetric s' d := by
  refine ⟨hd.one_le.trans hss', hd.nonneg, fun x y ↦ hd.eq_zero_iff, hd.symm,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  have hsum : 0 ≤ d x u + d u v + d v y :=
    add_nonneg (add_nonneg (hd.nonneg x u) (hd.nonneg u v)) (hd.nonneg v y)
  exact (hd.quadrilateral hux huy hvx hvy huv).trans (mul_le_mul_of_nonneg_right hss' hsum)

/-- $\varepsilon$-$N$ characterization of sequential convergence in a $b$-rectangular metric
space. -/
theorem IsRectangularBMetric.convergesTo_iff_eps {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} {l : X} :
    BMetric.ConvergesTo d x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (x n) l < ε := by
  rw [BMetric.convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)] at hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)]
    exact hN n hn

/-- Every constant sequence converges to its value in a $b$-rectangular metric space. -/
theorem IsRectangularBMetric.convergesTo_const {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (c : X) :
    BMetric.ConvergesTo d (fun _ ↦ c) c := by
  rw [BMetric.convergesTo_iff]
  simp [hd.self c]

/-- Every constant sequence in a $b$-rectangular metric space is Cauchy. -/
theorem IsRectangularBMetric.isCauchySeq_const {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (c : X) :
    BMetric.IsCauchySeq d (fun _ ↦ c) := by
  rw [BMetric.isCauchySeq_iff]
  intro ε hε
  exact ⟨0, fun _ _ _ _ ↦ by simpa [hd.self c] using hε⟩

/-- Adjacent distances $d(x_n, x_{n+1})$ tend to $0$ along any Cauchy sequence in a $b$-rectangular
metric space. -/
theorem IsRectangularBMetric.tendsto_succ_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} (hx : BMetric.IsCauchySeq d x) :
    Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) := by
  rw [BMetric.isCauchySeq_iff] at hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (Nat.le_succ_of_le hn)

/-- Two-step distances $d(x_n, x_{n+2})$ tend to $0$ along any Cauchy sequence in a $b$-rectangular
metric space. -/
theorem IsRectangularBMetric.tendsto_add_two_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} (hx : BMetric.IsCauchySeq d x) :
    Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0) := by
  rw [BMetric.isCauchySeq_iff] at hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 2) (by omega)

/-- On any nontrivial carrier, the identically zero function is not a $b$-rectangular metric for any
constant $s \in \mathbb{R}$. -/
theorem not_isRectangularBMetric_const_zero [Nontrivial X] (s : ℝ) :
    ¬ IsRectangularBMetric s (fun _ _ : X ↦ (0 : ℝ)) := by
  intro hd
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (hd.eq_zero_iff.mp rfl)

end Definition

/-! ### Metric and $b$-Metric Space Bridges -/

section Bridges

variable {X : Type*}

/-- Every metric space $(X, \mathrm{dist})$ is a $b$-rectangular metric space with constant
$s = 1$. -/
theorem isRectangularBMetric_dist [MetricSpace X] :
    IsRectangularBMetric 1 (dist : X → X → ℝ) := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm,
    fun x y u v _ _ _ _ _ ↦ ?_⟩
  simpa using dist_triangle4 x u v y

/-- A function $d : X \times X \to \mathbb{R}$ is a $b$-rectangular metric with constant $s = 1$ if
and only if it satisfies nonnegativity, point separation, symmetry, and the unscaled quadrilateral
inequality $d(x, y) \le d(x, u) + d(u, v) + d(v, y)$ for distinct
$u, v \in X \setminus \{x, y\}$. -/
theorem isRectangularBMetric_one_iff {d : X → X → ℝ} :
    IsRectangularBMetric 1 d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ d x u + d u v + d v y := by
  simp [IsRectangularBMetric]

private lemma rpow_add_three_le {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 1 ≤ s) :
    (a + b + c) ^ s ≤ 3 ^ (s - 1) * (a ^ s + b ^ s + c ^ s) := by
  have hconv := convexOn_rpow hs
  have hbc : (1 / 2 * b + 1 / 2 * c) ^ s ≤ 1 / 2 * b ^ s + 1 / 2 * c ^ s :=
    hconv.2 (mem_Ici.mpr hb) (mem_Ici.mpr hc) (by norm_num) (by norm_num) (by norm_num)
  have habc :
      (1 / 3 * a + 2 / 3 * (1 / 2 * b + 1 / 2 * c)) ^ s ≤
        1 / 3 * a ^ s + 2 / 3 * (1 / 2 * b + 1 / 2 * c) ^ s :=
    hconv.2 (mem_Ici.mpr ha) (mem_Ici.mpr (by positivity))
      (by norm_num) (by norm_num) (by norm_num)
  have hmean : ((a + b + c) / 3) ^ s ≤ (a ^ s + b ^ s + c ^ s) / 3 := by
    have heq : 1 / 3 * a + 2 / 3 * (1 / 2 * b + 1 / 2 * c) = (a + b + c) / 3 := by ring
    rw [heq] at habc
    linarith
  rw [Real.div_rpow (by positivity) (by norm_num) s] at hmean
  have h3s_pos : (0 : ℝ) < 3 ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hmul := (div_le_iff₀ h3s_pos).mp hmean
  have h3sub : (3 : ℝ) ^ (s - 1) = 3 ^ s / 3 := by
    rw [Real.rpow_sub (by norm_num) s 1, Real.rpow_one]
  rw [h3sub]
  linarith

/-- For any metric space $(X, \mathrm{dist})$ and exponent $s \ge 1$, the $s$-power distance
$(x, y) \mapsto \mathrm{dist}(x, y)^s$ is a $b$-rectangular metric on $X$ with constant
$3^{s - 1}$. -/
theorem rpow_dist_isRectangularBMetric [MetricSpace X] {s : ℝ} (hs : 1 ≤ s) :
    IsRectangularBMetric (3 ^ (s - 1)) (fun x y : X ↦ dist x y ^ s) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  refine ⟨Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hs),
    fun _ _ ↦ Real.rpow_nonneg dist_nonneg s,
    fun x y ↦ (Real.rpow_eq_zero dist_nonneg hs0).trans dist_eq_zero,
    fun x y ↦ by dsimp only; rw [dist_comm],
    fun x y u v _ _ _ _ _ ↦ ?_⟩
  calc
    dist x y ^ s ≤ (dist x u + dist u v + dist v y) ^ s :=
      Real.rpow_le_rpow dist_nonneg (dist_triangle4 x u v y) (zero_le_one.trans hs)
    _ ≤ 3 ^ (s - 1) * (dist x u ^ s + dist u v ^ s + dist v y ^ s) :=
      rpow_add_three_le dist_nonneg dist_nonneg dist_nonneg hs

/-- If $(X, \mathrm{dist})$ is a complete metric space and $s \ge 1$, then $X$ equipped with the
$s$-power distance $(x, y) \mapsto \mathrm{dist}(x, y)^s$ is complete in the sense of
`BMetric.IsComplete`. -/
theorem rpow_dist_isComplete [MetricSpace X] [CompleteSpace X] {s : ℝ} (hs : 1 ≤ s) :
    BMetric.IsComplete (fun x y : X ↦ dist x y ^ s) := by
  rw [BMetric.isComplete_iff]
  intro x hx
  rw [BMetric.isCauchySeq_iff] at hx
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hx (ε ^ s) (Real.rpow_pos_of_pos hε s) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : dist (x m) (x n) ^ s < ε ^ s := hN m hm n hn
    by_contra! hge
    exact not_le_of_gt hlt (Real.rpow_le_rpow hε.le hge hs_pos.le)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  rw [(rpow_dist_isRectangularBMetric hs).convergesTo_iff_eps]
  intro ε hε
  have hδ : 0 < ε ^ (1 / s) := Real.rpow_pos_of_pos hε (1 / s)
  rcases Metric.tendsto_atTop.mp hl (ε ^ (1 / s)) hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    dist (x n) l ^ s < (ε ^ (1 / s)) ^ s :=
      Real.rpow_lt_rpow dist_nonneg (hN n hn) hs_pos
    _ = ε := by
      rw [← Real.rpow_mul hε.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]

end Bridges

end RectangularBMetric

namespace BMetric

/-- Every $b$-metric with constant $s$ is a $b$-rectangular metric with constant $s^2$. -/
theorem IsBMetric.isRectangularBMetric_sq {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) : RectangularBMetric.IsRectangularBMetric (s ^ 2) d := by
  have hs1 : 1 ≤ s := hd.one_le
  have hs0 : 0 ≤ s := hd.s_nonneg
  refine ⟨by nlinarith, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
    fun x y u v _ _ _ _ _ ↦ ?_⟩
  have h1 : d x y ≤ s * (d x u + d u y) := hd.triangle x y u
  have h2 : d u y ≤ s * (d u v + d v y) := hd.triangle u y v
  have hxu : 0 ≤ d x u := hd.nonneg x u
  calc
    d x y ≤ s * (d x u + d u y) := h1
    _ = s * d x u + s * d u y := by ring
    _ ≤ s ^ 2 * d x u + s * (s * (d u v + d v y)) :=
      add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : s ≤ s ^ 2) hxu)
        (mul_le_mul_of_nonneg_left h2 hs0)
    _ = s ^ 2 * (d x u + d u v + d v y) := by ring

end BMetric

namespace RectangularBMetric

/-! ### Branciari's Non-Unique-Limit Space -/

/-- Carrier of Branciari's rectangular metric space $\{a, b\} \sqcup \mathbb{N}$, represented as
`Bool ⊕ ℕ`. -/
abbrev BranciariPt : Type := Bool ⊕ ℕ

/-- Branciari's $1$-rectangular distance on `BranciariPt = Bool ⊕ ℕ`:
$d(z, z) = 0$, $d(\mathrm{inl}\ a, \mathrm{inl}\ b) = 1$ for $a \ne b$,
$d(\mathrm{inl}\ a, \mathrm{inr}\ n) = d(\mathrm{inr}\ n, \mathrm{inl}\ a) = \frac{1}{n + 1}$, and
$d(\mathrm{inr}\ m, \mathrm{inr}\ n) = 1$ for $m \ne n$. -/
noncomputable def branciariDist : BranciariPt → BranciariPt → ℝ := fun x y ↦
  match x, y with
  | .inl a, .inl b => if a = b then 0 else 1
  | .inl _, .inr n => 1 / ((n : ℝ) + 1)
  | .inr n, .inl _ => 1 / ((n : ℝ) + 1)
  | .inr m, .inr n => if m = n then 0 else 1

/-- Definitional unfolding of `RectangularBMetric.branciariDist`. -/
lemma branciariDist_def (x y : BranciariPt) :
    branciariDist x y =
      match x, y with
      | .inl a, .inl b => if a = b then 0 else 1
      | .inl _, .inr n => 1 / ((n : ℝ) + 1)
      | .inr n, .inl _ => 1 / ((n : ℝ) + 1)
      | .inr m, .inr n => if m = n then 0 else 1 := rfl

/-- Pointwise evaluation formula for `RectangularBMetric.branciariDist`. -/
@[simp, grind =]
lemma branciariDist_apply (x y : BranciariPt) :
    branciariDist x y =
      match x, y with
      | .inl a, .inl b => if a = b then 0 else 1
      | .inl _, .inr n => 1 / ((n : ℝ) + 1)
      | .inr n, .inl _ => 1 / ((n : ℝ) + 1)
      | .inr m, .inr n => if m = n then 0 else 1 := rfl

private lemma branciariDist_nonneg (x y : BranciariPt) : 0 ≤ branciariDist x y := by
  rcases x with a | m <;> rcases y with b | n <;> simp only [branciariDist_apply]
  · split_ifs <;> norm_num
  · positivity
  · positivity
  · split_ifs <;> norm_num

private lemma branciariDist_le_one (x y : BranciariPt) : branciariDist x y ≤ 1 := by
  rcases x with a | m <;> rcases y with b | n <;> simp only [branciariDist_apply]
  · split_ifs <;> norm_num
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  · split_ifs <;> norm_num

private lemma branciariDist_eq_zero_iff {x y : BranciariPt} :
    branciariDist x y = 0 ↔ x = y := by
  rcases x with a | m <;> rcases y with b | n <;> simp only [branciariDist_apply]
  · split_ifs with h <;> simp [h]
  · simp [Nat.cast_add_one_ne_zero]
  · simp [Nat.cast_add_one_ne_zero]
  · split_ifs with h <;> simp [h]

private lemma branciariDist_symm (x y : BranciariPt) : branciariDist x y = branciariDist y x := by
  rcases x with a | m <;> rcases y with b | n <;>
    simp [branciariDist_apply, eq_comm]

private lemma branciariDist_inl_eq_one {a b : Bool}
    (h : (Sum.inl a : BranciariPt) ≠ .inl b) :
    branciariDist (.inl a) (.inl b) = 1 := by
  have hab : a ≠ b := fun heq ↦ h (congrArg Sum.inl heq)
  simp [branciariDist_apply, hab]

private lemma branciariDist_inr_eq_one {m n : ℕ}
    (h : (Sum.inr m : BranciariPt) ≠ .inr n) :
    branciariDist (.inr m) (.inr n) = 1 := by
  have hmn : m ≠ n := fun heq ↦ h (congrArg Sum.inr heq)
  simp [branciariDist_apply, hmn]

/-- Branciari's distance `branciariDist` is a $b$-rectangular metric with constant $s = 1$. -/
theorem isRectangularBMetric_one_branciariDist : IsRectangularBMetric 1 branciariDist := by
  rw [isRectangularBMetric_one_iff]
  refine ⟨branciariDist_nonneg, fun _ _ ↦ branciariDist_eq_zero_iff, branciariDist_symm,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have h0 : branciariDist x x = 0 := branciariDist_eq_zero_iff.mpr rfl
    linarith [branciariDist_nonneg x u, branciariDist_nonneg u v, branciariDist_nonneg v x]
  have hle1 : branciariDist x y ≤ 1 := branciariDist_le_one x y
  have hxu0 : 0 ≤ branciariDist x u := branciariDist_nonneg x u
  have huv0 : 0 ≤ branciariDist u v := branciariDist_nonneg u v
  have hvy0 : 0 ≤ branciariDist v y := branciariDist_nonneg v y
  rcases x with ax | nx <;> rcases u with au | nu <;>
    rcases v with av | nv <;> rcases y with ay | ny
  · linarith [branciariDist_inl_eq_one hux.symm]
  · linarith [branciariDist_inl_eq_one hux.symm]
  · linarith [branciariDist_inl_eq_one hux.symm]
  · linarith [branciariDist_inl_eq_one hux.symm]
  · linarith [branciariDist_inl_eq_one hvy]
  · have h1 : branciariDist (.inl ax) (.inr ny) = branciariDist (.inl av) (.inr ny) := by simp
    linarith
  · linarith [branciariDist_inr_eq_one huv]
  · linarith [branciariDist_inr_eq_one huv]
  · linarith [branciariDist_inl_eq_one huv]
  · linarith [branciariDist_inl_eq_one huv]
  · have h1 : branciariDist (.inr nx) (.inl ay) = branciariDist (.inr nx) (.inl au) := by simp
    linarith
  · linarith [branciariDist_inr_eq_one hvy]
  · linarith [branciariDist_inr_eq_one hux.symm]
  · linarith [branciariDist_inr_eq_one hux.symm]
  · linarith [branciariDist_inr_eq_one hux.symm]
  · linarith [branciariDist_inr_eq_one hux.symm]

private lemma branciari_two_val_of_lt_half {p q z : BranciariPt} (hpq : p ≠ q)
    (hpq_lt : branciariDist p q < 1 / 2) (hpz : branciariDist p z < 1 / 2)
    (hqz : branciariDist q z < 1 / 2) :
    z = p ∨ z = q := by
  rcases p with ap | np <;> rcases q with aq | nq
  · simp only [branciariDist_apply] at hpq_lt
    split_ifs at hpq_lt with h
    · exact False.elim (hpq (congrArg Sum.inl h))
    · norm_num at hpq_lt
  · rcases z with az | nz
    · by_cases haz : az = ap
      · exact Or.inl (congrArg Sum.inl haz)
      · simp only [branciariDist_apply, Ne.symm haz, ↓reduceIte] at hpz
        norm_num at hpz
    · by_cases hnz : nz = nq
      · exact Or.inr (congrArg Sum.inr hnz)
      · simp only [branciariDist_apply, Ne.symm hnz, ↓reduceIte] at hqz
        norm_num at hqz
  · rcases z with az | nz
    · by_cases haz : az = aq
      · exact Or.inr (congrArg Sum.inl haz)
      · simp only [branciariDist_apply, Ne.symm haz, ↓reduceIte] at hqz
        norm_num at hqz
    · by_cases hnz : nz = np
      · exact Or.inl (congrArg Sum.inr hnz)
      · simp only [branciariDist_apply, Ne.symm hnz, ↓reduceIte] at hpz
        norm_num at hpz
  · simp only [branciariDist_apply] at hpq_lt
    split_ifs at hpq_lt with h
    · exact False.elim (hpq (congrArg Sum.inr h))
    · norm_num at hpq_lt

/-- Branciari's rectangular metric space `(BranciariPt, branciariDist)` is complete: every Cauchy
sequence is eventually constant and therefore convergent. -/
theorem isComplete_branciariDist : BMetric.IsComplete branciariDist := by
  rw [BMetric.isComplete_iff]
  intro z hz
  rw [BMetric.isCauchySeq_iff] at hz
  rcases hz (1 / 2) (by norm_num) with ⟨N₀, hN₀⟩
  by_cases hconst : ∀ k ≥ N₀, z k = z N₀
  · refine ⟨z N₀, ?_⟩
    rw [isRectangularBMetric_one_branciariDist.convergesTo_iff_eps]
    intro ε hε
    refine ⟨N₀, fun k hk ↦ ?_⟩
    rw [hconst k hk, isRectangularBMetric_one_branciariDist.self]
    exact hε
  · push Not at hconst
    rcases hconst with ⟨k₁, hk₁, hne⟩
    have hδ : 0 < branciariDist (z N₀) (z k₁) :=
      isRectangularBMetric_one_branciariDist.pos_of_ne hne.symm
    rcases hz (branciariDist (z N₀) (z k₁)) hδ with ⟨N₁, hN₁⟩
    let N := max N₀ N₁
    refine ⟨z N, ?_⟩
    rw [isRectangularBMetric_one_branciariDist.convergesTo_iff_eps]
    intro ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hN_ge0 : N₀ ≤ N := le_max_left _ _
    have hN_ge1 : N₁ ≤ N := le_max_right _ _
    have hk_ge0 : N₀ ≤ k := hN_ge0.trans hk
    have hk_ge1 : N₁ ≤ k := hN_ge1.trans hk
    have hzN_mem : z N = z N₀ ∨ z N = z k₁ :=
      branciari_two_val_of_lt_half hne.symm (hN₀ N₀ le_rfl k₁ hk₁)
        (hN₀ N₀ le_rfl N hN_ge0) (hN₀ k₁ hk₁ N hN_ge0)
    have hzk_mem : z k = z N₀ ∨ z k = z k₁ :=
      branciari_two_val_of_lt_half hne.symm (hN₀ N₀ le_rfl k₁ hk₁)
        (hN₀ N₀ le_rfl k hk_ge0) (hN₀ k₁ hk₁ k hk_ge0)
    have hlt_δ : branciariDist (z k) (z N) < branciariDist (z N₀) (z k₁) :=
      hN₁ k hk_ge1 N hN_ge1
    have heq : z k = z N := by
      rcases hzk_mem with hk0 | hk1 <;> rcases hzN_mem with hN0 | hN1
      · rw [hk0, hN0]
      · exfalso
        rw [hk0, hN1] at hlt_δ
        exact lt_irrefl _ hlt_δ
      · exfalso
        rw [hk1, hN0, branciariDist_symm] at hlt_δ
        exact lt_irrefl _ hlt_δ
      · rw [hk1, hN1]
    rw [heq, isRectangularBMetric_one_branciariDist.self]
    exact hε

/-- Branciari's distance `branciariDist` fails the ordinary metric triangle inequality, so it is
not a $b$-metric with constant $s = 1$. -/
theorem not_isBMetric_one_branciariDist : ¬ BMetric.IsBMetric 1 branciariDist := by
  intro hd
  have htri := hd.triangle (.inl false) (.inl true) (.inr 2)
  norm_num [branciariDist_apply] at htri

private lemma convergesTo_branciariDist_inl (b : Bool) :
    BMetric.ConvergesTo branciariDist (fun n : ℕ ↦ (Sum.inr n : BranciariPt)) (.inl b) := by
  rw [isRectangularBMetric_one_branciariDist.convergesTo_iff_eps]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [branciariDist_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hn_pos]
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (n : ℝ) + 1)
  linarith

/-- In Branciari's space, the sequence $x_n = \mathrm{inr}\ n$ converges to
$\mathrm{inl}\ \mathrm{false}$. -/
theorem convergesTo_branciariDist_false :
    BMetric.ConvergesTo branciariDist (fun n : ℕ ↦ (Sum.inr n : BranciariPt)) (.inl false) :=
  convergesTo_branciariDist_inl false

/-- In Branciari's space, the sequence $x_n = \mathrm{inr}\ n$ converges to
$\mathrm{inl}\ \mathrm{true}$. -/
theorem convergesTo_branciariDist_true :
    BMetric.ConvergesTo branciariDist (fun n : ℕ ↦ (Sum.inr n : BranciariPt)) (.inl true) :=
  convergesTo_branciariDist_inl true

/-- Non-uniqueness of limits in complete $1$-rectangular metric spaces: there exist a complete
$1$-rectangular metric $d$ on `BranciariPt`, an injective sequence $x$, and two distinct points
$l_1 \ne l_2$ to which $x$ simultaneously converges. -/
theorem exists_nonunique_limit_isRectangularBMetric :
    ∃ (d : BranciariPt → BranciariPt → ℝ) (x : ℕ → BranciariPt) (l₁ l₂ : BranciariPt),
      IsRectangularBMetric 1 d ∧ BMetric.IsComplete d ∧ Function.Injective x ∧
        l₁ ≠ l₂ ∧ BMetric.ConvergesTo d x l₁ ∧ BMetric.ConvergesTo d x l₂ :=
  ⟨branciariDist, fun n ↦ .inr n, .inl false, .inl true,
    isRectangularBMetric_one_branciariDist, isComplete_branciariDist, Sum.inr_injective,
    by decide, convergesTo_branciariDist_false, convergesTo_branciariDist_true⟩

/-! ### Star Rectangular Metric Space -/

/-- Carrier of the star rectangular metric space $\{w\} \sqcup (\{0, 1\} \times \mathbb{N})$,
represented as `Option (Bool × ℕ)` with hub `none`. -/
abbrev StarPt : Type := Option (Bool × ℕ)

/-- The star $1$-rectangular distance on `StarPt = Option (Bool × ℕ)`:
$d(\mathrm{none}, \mathrm{none}) = 0$,
$d(\mathrm{none}, \mathrm{some}(i, k)) = d(\mathrm{some}(i, k), \mathrm{none}) = \frac{1}{k + 2}$,
and $d(\mathrm{some}\ p, \mathrm{some}\ q) = 10$ for $p \ne q$. -/
noncomputable def starDist : StarPt → StarPt → ℝ := fun x y ↦
  match x, y with
  | none, none => 0
  | none, some (_, k) => 1 / ((k : ℝ) + 2)
  | some (_, k), none => 1 / ((k : ℝ) + 2)
  | some p, some q => if p = q then 0 else 10

/-- Definitional unfolding of `RectangularBMetric.starDist`. -/
lemma starDist_def (x y : StarPt) :
    starDist x y =
      match x, y with
      | none, none => 0
      | none, some (_, k) => 1 / ((k : ℝ) + 2)
      | some (_, k), none => 1 / ((k : ℝ) + 2)
      | some p, some q => if p = q then 0 else 10 := rfl

/-- Pointwise evaluation formula for `RectangularBMetric.starDist`. -/
@[simp, grind =]
lemma starDist_apply (x y : StarPt) :
    starDist x y =
      match x, y with
      | none, none => 0
      | none, some (_, k) => 1 / ((k : ℝ) + 2)
      | some (_, k), none => 1 / ((k : ℝ) + 2)
      | some p, some q => if p = q then 0 else 10 := rfl

private lemma starDist_nonneg (x y : StarPt) : 0 ≤ starDist x y := by
  rcases x with _ | ⟨_, j⟩ <;> rcases y with _ | ⟨_, k⟩ <;> simp only [starDist_apply]
  · norm_num
  · positivity
  · positivity
  · split_ifs <;> norm_num

private lemma starDist_le_ten (x y : StarPt) : starDist x y ≤ 10 := by
  rcases x with _ | ⟨_, j⟩ <;> rcases y with _ | ⟨_, k⟩ <;> simp only [starDist_apply]
  · norm_num
  · have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  · have h1 : 1 / ((j : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  · split_ifs <;> norm_num

private lemma starDist_eq_zero_iff {x y : StarPt} : starDist x y = 0 ↔ x = y := by
  rcases x with _ | p <;> rcases y with _ | q
  · simp [starDist_apply]
  · constructor
    · intro h
      have hpos : 0 < starDist none (some q) := by
        simp only [starDist_apply]
        positivity
      linarith
    · rintro ⟨⟩
  · constructor
    · intro h
      have hpos : 0 < starDist (some p) none := by
        simp only [starDist_apply]
        positivity
      linarith
    · rintro ⟨⟩
  · by_cases hpq : p = q
    · simp [starDist_apply, hpq]
    · simp [starDist_apply, hpq]

private lemma starDist_symm (x y : StarPt) : starDist x y = starDist y x := by
  rcases x with _ | p <;> rcases y with _ | q <;> simp [starDist_apply, eq_comm]

/-- The star distance `starDist` on `Option (Bool × ℕ)` is a $b$-rectangular metric with constant
$s = 1$. -/
theorem isRectangularBMetric_one_starDist : IsRectangularBMetric 1 starDist := by
  rw [isRectangularBMetric_one_iff]
  refine ⟨starDist_nonneg, fun _ _ ↦ starDist_eq_zero_iff, starDist_symm,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have h0 : starDist x x = 0 := starDist_eq_zero_iff.mpr rfl
    linarith [starDist_nonneg x u, starDist_nonneg u v, starDist_nonneg v x]
  have hle10 : starDist x y ≤ 10 := starDist_le_ten x y
  have hxu0 : 0 ≤ starDist x u := starDist_nonneg x u
  have huv0 : 0 ≤ starDist u v := starDist_nonneg u v
  have hvy0 : 0 ≤ starDist v y := starDist_nonneg v y
  rcases x with _ | px <;> rcases u with _ | pu <;>
    rcases v with _ | pv <;> rcases y with _ | py
  · exact False.elim (hux rfl)
  · exact False.elim (hux rfl)
  · exact False.elim (hux rfl)
  · exact False.elim (hux rfl)
  · exact False.elim (hvx rfl)
  · exact False.elim (hvx rfl)
  · exact False.elim (hxy rfl)
  · have h10 : starDist (some pu) (some pv) = 10 := by simp [Option.some_inj.ne.mp huv]
    linarith
  · exact False.elim (huv rfl)
  · exact False.elim (huv rfl)
  · exact False.elim (huy rfl)
  · have h10 : starDist (some pv) (some py) = 10 := by simp [Option.some_inj.ne.mp hvy]
    linarith
  · exact False.elim (hvy rfl)
  · have h10 : starDist (some px) (some pu) = 10 := by simp [Option.some_inj.ne.mp (Ne.symm hux)]
    linarith
  · have h10 : starDist (some px) (some pu) = 10 := by simp [Option.some_inj.ne.mp (Ne.symm hux)]
    linarith
  · have h10 : starDist (some px) (some pu) = 10 := by simp [Option.some_inj.ne.mp (Ne.symm hux)]
    linarith

/-- The star distance `starDist` fails the ordinary metric triangle inequality, so it is not a
$b$-metric with constant $s = 1$. -/
theorem not_isBMetric_one_starDist : ¬ BMetric.IsBMetric 1 starDist := by
  intro hd
  have htri := hd.triangle (some (false, 0)) (some (true, 0)) none
  norm_num [starDist_apply] at htri

/-- Along either ray $k \mapsto \mathrm{some}(b, k)$ in `StarPt`, the sequence converges to the hub
`none` with respect to `starDist`. -/
theorem convergesTo_starDist_some (b : Bool) :
    BMetric.ConvergesTo starDist (fun k : ℕ ↦ (some (b, k) : StarPt)) none := by
  rw [isRectangularBMetric_one_starDist.convergesTo_iff_eps]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  simp only [starDist_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [div_lt_iff₀ hk_pos]
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hmul := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (k : ℝ) + 2)
  linarith

/-- Neither ray $k \mapsto \mathrm{some}(b, k)$ in `StarPt` is Cauchy with respect to `starDist`,
witnessing that convergent injective sequences in $1$-rectangular metric spaces need not be
Cauchy. -/
theorem not_isCauchySeq_starDist_some (b : Bool) :
    ¬ BMetric.IsCauchySeq starDist (fun k : ℕ ↦ (some (b, k) : StarPt)) := by
  rw [BMetric.isCauchySeq_iff]
  intro hc
  rcases hc 1 zero_lt_one with ⟨N, hN⟩
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : (b, N) ≠ (b, N + 1) := by simp
  simp [starDist_apply, hne] at hlt

end RectangularBMetric
