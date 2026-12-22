module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.BMetricSpace.Rectangular
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Tactic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Rectangular $b$-Metric Spaces, Asymptotic Distortion, and Non-Cauchy Subsequence Extraction

This module develops the foundational theory of George–Radenović–Reshma–Shukla rectangular
$b$-metric spaces $(X, d)$ with dilation parameter $s \ge 1$, extended-real sequential
semicontinuity, Roshan–Parvaneh–Kadelburg–Hussain asymptotic distortion bounds, and
Kari–Rossafi–Marhrani–Aamri non-Cauchy subsequence extraction:

1. **Rectangular $b$-metrics and collapse under endpoint coincidence**:
   `PaperLib.BRectangularMetric.IsRectangularBMetric`, pairwise-distinct and set-difference
   characterizations, monotonicity in $s$, pullback/restriction/scaling closure, vacuous
   satisfaction on carriers of cardinality at most $3$, and collapse to `BMetric.IsBMetric s d`
   when endpoint exclusions $u, v \notin \{x, y\}$ are dropped
   (`PaperLib.BRectangularMetric.isBMetric_of_forall_ne_rect`).
2. **Metric bridges and optimal squared-distance constant**: equivalence at $s = 1$ with
   `PaperLib.RectangularMetric.IsRectangularMetric`, inclusion of every `BMetric.IsBMetric s d`
   with parameter $s^2$, ordinary metric inclusion, and exact parameter $s = 3$ for
   `BMetric.sqDist` on `ℝ` (`PaperLib.BRectangularMetric.isRectangularBMetric_three_sqDist`,
   `PaperLib.BRectangularMetric.not_isRectangularMetric_sqDist`).
3. **Sequential convergence, `EReal` semicontinuity, and Cauchy limit uniqueness**:
   `PaperLib.BRectangularMetric.ConvergesTo`, `PaperLib.BRectangularMetric.IsCauchySeq`,
   `PaperLib.BRectangularMetric.IsComplete`,
   `PaperLib.BRectangularMetric.IsSeqLowerSemicontinuous`,
   `PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous`, bridges to rectangular metrics,
   $b$-metrics, and first-countable metric spaces, finite-space completeness, and uniqueness of
   limits of Cauchy sequences for every $s \ge 1$
   (`PaperLib.BRectangularMetric.IsRectangularBMetric.convergesTo_unique_of_isCauchySeq`).
4. **Roshan asymptotic distortion bounds and separation sharpness**: two-sequence and one-sequence
   Cauchy $\liminf$/$\limsup$ bounds in $[\frac{1}{s}d(x, y), s\,d(x, y)]$, automatic eventual
   separation of Cauchy sequences with distinct limits, Bolzano–Weierstrass subsequence extraction,
   and the counterexample on `Bool ⊕ ℕ` refuting omission of $u_n \ne v_n$ eventually.
5. **Kari–Rossafi non-Cauchy subsequence extraction and stuttering counterexample**: simultaneous
   four-sequence extraction for injective non-Cauchy sequences with $d(u_n, u_{n+1}) \to 0$ and
   $d(u_n, u_{n+2}) \to 0$, and the non-injective stuttering counterexample
   `PaperLib.BRectangularMetric.stutterNonCauchySeq` on
   `(Bool ⊕ ℕ, PaperLib.RectangularMetric.nonHausdorffDist)`.

## Main declarations

- `PaperLib.BRectangularMetric.IsRectangularBMetric`,
  `PaperLib.BRectangularMetric.isBMetric_of_forall_ne_rect`,
  `PaperLib.BRectangularMetric.isRectangularBMetric_one_iff`,
  `PaperLib.BRectangularMetric.IsRectangularBMetric.of_isRectangularMetric`,
  `PaperLib.BRectangularMetric.IsRectangularBMetric.of_isBMetric`,
  `PaperLib.BRectangularMetric.isRectangularBMetric_dist`,
  `PaperLib.BRectangularMetric.isRectangularBMetric_three_sqDist`,
  `PaperLib.BRectangularMetric.not_isRectangularMetric_sqDist`.
- `PaperLib.BRectangularMetric.ConvergesTo`, `PaperLib.BRectangularMetric.IsCauchySeq`,
  `PaperLib.BRectangularMetric.IsComplete`,
  `PaperLib.BRectangularMetric.IsSeqLowerSemicontinuous`,
  `PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous`,
  `PaperLib.BRectangularMetric.isSeqLowerSemicontinuous_dist_iff`,
  `PaperLib.BRectangularMetric.isSeqUpperSemicontinuous_dist_iff`,
  `PaperLib.BRectangularMetric.IsRectangularBMetric.convergesTo_unique_of_isCauchySeq`.
- `PaperLib.BRectangularMetric` asymptotic distortion & extraction results:
  - `IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo`,
  - `IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq`,
  - `exists_not_dist_div_le_liminf_without_eventually_ne`,
  - `IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective`,
  - `IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective`,
  - `IsRectangularBMetric.exists_liminf_limsup_of_not_isCauchySeq_of_injective`,
  - `stutterNonCauchySeq`, `not_all_liminf_ge_stutterNonCauchySeq`.

## References

* Mohamed Rossafi, Abdelkarim Kari, Arsalan Hojjat Ansari, *C-class functions and fixed points
  for weakly contractive mappings in rectangular b-metric spaces*, arXiv:2305.11925 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.BRectangularMetric

/-! ### George–Radenović–Reshma–Shukla Rectangular $b$-Metrics -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *rectangular $b$-metric* with coefficient $s$
if $s \ge 1$, $d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d$ is symmetric, and
$d(x, y) \le s (d(x, u) + d(u, v) + d(v, y))$ whenever $u, v \in X \setminus \{x, y\}$ satisfy
$u \ne v$. -/
abbrev IsRectangularBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  RectangularBMetric.IsRectangularBMetric s d

/-- Definitional unfolding of `PaperLib.BRectangularMetric.IsRectangularBMetric`. -/
lemma isRectangularBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsRectangularBMetric s d =
      (1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y)) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.IsRectangularBMetric`. -/
@[grind =] lemma isRectangularBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y) := Iff.rfl

/-- Equivalent set-difference formulation of `PaperLib.BRectangularMetric.IsRectangularBMetric`
quantifying $u, v \in X \setminus \{x, y\}$ with $u \ne v$. -/
theorem isRectangularBMetric_iff_mem_diff {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y, ∀ u ∈ (Set.univ : Set X) \ {x, y}, ∀ v ∈ (Set.univ : Set X) \ {x, y},
          u ≠ v → d x y ≤ s * (d x u + d u v + d v y) := by
  simp only [isRectangularBMetric_iff, Set.mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff,
    not_or, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun h x y u hu v hv huv ↦ h x y u v hu.1 hu.2 hv.1 hv.2 huv,
    fun h x y u v hux huy hvx hvy huv ↦ h x y u ⟨hux, huy⟩ v ⟨hvx, hvy⟩ huv⟩

/-- Characterization of `PaperLib.BRectangularMetric.IsRectangularBMetric` restricting the
quadrilateral inequality to quadruples of pairwise distinct points ($x \ne y$ in addition to
$u, v \in X \setminus \{x, y\}$ with $u \ne v$). -/
theorem isRectangularBMetric_iff_pairwise_ne {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y u v, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y) := by
  rw [isRectangularBMetric_iff]
  refine and_congr_right fun hs ↦ and_congr_right fun hnonneg ↦ and_congr_right fun heq ↦
    and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y u v _ hux huy hvx hvy huv ↦ h x y u v hux huy hvx hvy huv,
    fun h x y u v hux huy hvx hvy huv ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [(heq x x).mpr rfl]
    exact mul_nonneg (zero_le_one.trans hs)
      (add_nonneg (add_nonneg (hnonneg x u) (hnonneg u v)) (hnonneg v x))
  · exact h x y u v hxy hux huy hvx hvy huv

/-- The coefficient $s$ of a rectangular $b$-metric satisfies $1 \le s$. -/
lemma IsRectangularBMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) :
    1 ≤ s := RectangularBMetric.IsRectangularBMetric.one_le hd

/-- The coefficient $s$ of a rectangular $b$-metric is strictly positive. -/
lemma IsRectangularBMetric.pos {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) :
    0 < s := RectangularBMetric.IsRectangularBMetric.pos hd

/-- The coefficient $s$ of a rectangular $b$-metric is nonnegative. -/
lemma IsRectangularBMetric.s_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) :
    0 ≤ s := RectangularBMetric.IsRectangularBMetric.s_nonneg hd

/-- Every rectangular $b$-metric takes nonnegative values. -/
lemma IsRectangularBMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    (x y : X) : 0 ≤ d x y := RectangularBMetric.IsRectangularBMetric.nonneg hd x y

/-- A rectangular $b$-metric vanishes if and only if its arguments are equal. -/
lemma IsRectangularBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y : X} : d x y = 0 ↔ x = y := RectangularBMetric.IsRectangularBMetric.eq_zero_iff hd

/-- Self-distance vanishes in any rectangular $b$-metric space. -/
lemma IsRectangularBMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) (x : X) :
    d x x = 0 := RectangularBMetric.IsRectangularBMetric.self hd x

/-- Distinct points in a rectangular $b$-metric space have strictly positive distance. -/
lemma IsRectangularBMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  RectangularBMetric.IsRectangularBMetric.pos_of_ne hd hxy

/-- Symmetry of a rectangular $b$-metric. -/
lemma IsRectangularBMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    (x y : X) : d x y = d y x := RectangularBMetric.IsRectangularBMetric.symm hd x y

/-- Scaled quadrilateral inequality of a rectangular $b$-metric for distinct intermediate points
$u, v \notin \{x, y\}$. -/
lemma IsRectangularBMetric.rect {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y u v : X} (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    d x y ≤ s * (d x u + d u v + d v y) :=
  RectangularBMetric.IsRectangularBMetric.quadrilateral hd hux huy hvx hvy huv

/-- Monotonicity in the dilation parameter: if $d$ is a rectangular $b$-metric with coefficient
$s$ and $s \le s'$, then $d$ is a rectangular $b$-metric with coefficient $s'$. -/
theorem IsRectangularBMetric.mono_const {s s' : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (hss' : s ≤ s') : IsRectangularBMetric s' d :=
  RectangularBMetric.IsRectangularBMetric.mono_const hd hss'

/-- Pulling back a rectangular $b$-metric along an injective map yields a rectangular $b$-metric
with the same coefficient $s$. -/
theorem IsRectangularBMetric.comp_injective {Y : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {f : Y → X} (hf : Function.Injective f) :
    IsRectangularBMetric s (fun y₁ y₂ ↦ d (f y₁) (f y₂)) :=
  ⟨hd.one_le, fun y₁ y₂ ↦ hd.nonneg (f y₁) (f y₂),
    fun _ _ ↦ hd.eq_zero_iff.trans hf.eq_iff,
    fun y₁ y₂ ↦ hd.symm (f y₁) (f y₂),
    fun _ _ _ _ hux huy hvx hvy huv ↦
      hd.rect (hf.ne hux) (hf.ne huy) (hf.ne hvx) (hf.ne hvy) (hf.ne huv)⟩

/-- Restricting a rectangular $b$-metric on $X$ to any subset $Y \subseteq X$ yields a rectangular
$b$-metric on $Y$ with the same coefficient $s$. -/
theorem IsRectangularBMetric.restrict {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    (Y : Set X) : IsRectangularBMetric s (fun x y : Y ↦ d x.val y.val) :=
  hd.comp_injective Subtype.val_injective

/-- Scaling a rectangular $b$-metric by a positive real constant $c > 0$ preserves the rectangular
$b$-metric property with the same coefficient $s$. -/
theorem IsRectangularBMetric.const_mul {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {c : ℝ} (hc : 0 < c) : IsRectangularBMetric s (fun x y ↦ c * d x y) := by
  refine ⟨hd.one_le, fun x y ↦ mul_nonneg hc.le (hd.nonneg x y), fun x y ↦ ?_,
    fun x y ↦ congrArg (c * ·) (hd.symm x y), fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hd.eq_zero_iff]
  · have hrect := mul_le_mul_of_nonneg_left (hd.rect hux huy hvx hvy huv) hc.le
    linarith

/-- On any finite carrier of cardinality at most $3$, the quadrilateral inequality is vacuous on
pairwise distinct quadruples, so any nonnegative symmetric point-separating function is a
rectangular $b$-metric for every $s \ge 1$. -/
theorem isRectangularBMetric_of_card_le_three [Fintype X] (hcard : Fintype.card X ≤ 3)
    {s : ℝ} (hs : 1 ≤ s) {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    (heq : ∀ x y, d x y = 0 ↔ x = y) (hsymm : ∀ x y, d x y = d y x) :
    IsRectangularBMetric s d := by
  rw [isRectangularBMetric_iff_pairwise_ne]
  refine ⟨hs, hnonneg, heq, hsymm, fun x y u v hxy hux huy hvx hvy huv ↦ ?_⟩
  let f : Fin 4 → X := fun i ↦
    match i.val with
    | 0 => x
    | 1 => y
    | 2 => u
    | _ => v
  have hfinj : Function.Injective f := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩ hij <;> try omega
    all_goals first | exact absurd hij hxy | exact absurd hij hxy.symm |
      exact absurd hij hux | exact absurd hij hux.symm |
      exact absurd hij huy | exact absurd hij huy.symm |
      exact absurd hij hvx | exact absurd hij hvx.symm |
      exact absurd hij hvy | exact absurd hij hvy.symm |
      exact absurd hij huv | exact absurd hij huv.symm
  have h4 : Fintype.card (Fin 4) ≤ Fintype.card X := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at h4
  omega

/-- On any nontrivial carrier, the identically zero function is not a rectangular $b$-metric for
any real constant $s$. -/
theorem not_isRectangularBMetric_const_zero [Nontrivial X] (s : ℝ) :
    ¬ IsRectangularBMetric s (fun _ _ : X ↦ (0 : ℝ)) :=
  RectangularBMetric.not_isRectangularBMetric_const_zero s

/-- Omitting the endpoint exclusions $u, v \notin \{x, y\}$ in the quadrilateral bound collapses a
rectangular $b$-metric to a Bakhtin–Czerwik $b$-metric with the same constant $s$. -/
theorem isBMetric_of_forall_ne_rect {s : ℝ} {d : X → X → ℝ} (hs : 1 ≤ s)
    (hnonneg : ∀ x y, 0 ≤ d x y) (heq : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x)
    (hrect : ∀ x y u v, u ≠ v → d x y ≤ s * (d x u + d u v + d v y)) :
    BMetric.IsBMetric s d := by
  refine ⟨hs, hnonneg, heq, hsymm, fun x y z ↦ ?_⟩
  by_cases hzx : z = x
  · subst hzx
    rw [(heq z z).mpr rfl, zero_add]
    exact le_mul_of_one_le_left (hnonneg z y) hs
  · have h := hrect x y x z (Ne.symm hzx)
    rwa [(heq x x).mpr rfl, zero_add] at h

end Definition

/-! ### Bridges to Rectangular Metrics, $b$-Metrics, Metric Spaces, and `sqDist` -/

section Bridges

variable {X : Type*}

/-- At $s = 1$, `PaperLib.BRectangularMetric.IsRectangularBMetric 1 d` coincides with Branciari's
`PaperLib.RectangularMetric.IsRectangularMetric d`. -/
theorem isRectangularBMetric_one_iff {d : X → X → ℝ} :
    IsRectangularBMetric 1 d ↔ RectangularMetric.IsRectangularMetric d := by
  simp [isRectangularBMetric_iff, RectangularMetric.isRectangularMetric_iff]

/-- Every Branciari rectangular metric is a rectangular $b$-metric with coefficient $s$ for every
$s \ge 1$. -/
theorem IsRectangularBMetric.of_isRectangularMetric {d : X → X → ℝ}
    (hd : RectangularMetric.IsRectangularMetric d) {s : ℝ} (hs : 1 ≤ s) :
    IsRectangularBMetric s d :=
  (isRectangularBMetric_one_iff.mpr hd).mono_const hs

/-- Every $b$-metric with constant $s$ is a rectangular $b$-metric with coefficient $s^2$. -/
theorem IsRectangularBMetric.of_isBMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    IsRectangularBMetric (s ^ 2) d :=
  hd.isRectangularBMetric_sq

/-- Every ordinary metric space $(X, \mathrm{dist})$ is a rectangular $b$-metric space with
coefficient $1$. -/
theorem isRectangularBMetric_dist [MetricSpace X] :
    IsRectangularBMetric 1 (dist : X → X → ℝ) :=
  RectangularBMetric.isRectangularBMetric_dist

/-- The squared Euclidean distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$ is a rectangular
$b$-metric with optimal coefficient $s = 3$ (strictly sharper than $2^2 = 4$). -/
theorem isRectangularBMetric_three_sqDist : IsRectangularBMetric 3 BMetric.sqDist := by
  have hb := BMetric.isBMetric_two_sqDist
  refine ⟨by norm_num, hb.nonneg, fun _ _ ↦ hb.eq_zero_iff, hb.symm,
    fun x y u v _ _ _ _ _ ↦ ?_⟩
  simp only [BMetric.sqDist_apply]
  have hcs : 0 ≤ ((x - u) - (u - v)) ^ 2 + ((u - v) - (v - y)) ^ 2 + ((v - y) - (x - u)) ^ 2 := by
    positivity
  linarith

/-- The squared Euclidean distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$ is not a rectangular
$b$-metric for any parameter $s < 3$ (witnessed by the quadruple $0, 3, 1, 2$). -/
theorem not_isRectangularBMetric_sqDist_of_lt_three {s : ℝ} (hs : s < 3) :
    ¬ IsRectangularBMetric s BMetric.sqDist := by
  intro hd
  have h := hd.rect (x := (0 : ℝ)) (y := 3) (u := 1) (v := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [BMetric.sqDist_apply] at h
  linarith

/-- The squared Euclidean distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$ is not a Branciari
rectangular metric. -/
theorem not_isRectangularMetric_sqDist : ¬ RectangularMetric.IsRectangularMetric BMetric.sqDist :=
  fun hd ↦ not_isRectangularBMetric_sqDist_of_lt_three (by norm_num : (1 : ℝ) < 3)
    (isRectangularBMetric_one_iff.mpr hd)

end Bridges

/-! ### Sequences, Completeness, `EReal` Semicontinuity, and Cauchy Limit Uniqueness -/

section Sequences

variable {X : Type*}

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, d)$ *converges* to $a \in X$ if
$\lim_{n \to \infty} d(u_n, a) = 0$. -/
@[expose] def ConvergesTo (d : X → X → ℝ) (u : ℕ → X) (a : X) : Prop :=
  Tendsto (fun n ↦ d (u n) a) atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.BRectangularMetric.ConvergesTo`. -/
lemma convergesTo_def (d : X → X → ℝ) (u : ℕ → X) (a : X) :
    ConvergesTo d u a = Tendsto (fun n ↦ d (u n) a) atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.ConvergesTo`. -/
@[grind =] lemma convergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ Tendsto (fun n ↦ d (u n) a) atTop (nhds 0) := Iff.rfl

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, d)$ is *Cauchy* if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(u_m, u_n) < \varepsilon$ for all $m, n \ge N$. -/
@[expose] def IsCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε

/-- Definitional unfolding of `PaperLib.BRectangularMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsCauchySeq d u = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.IsCauchySeq`. -/
@[grind =] lemma isCauchySeq_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := Iff.rfl

/-- A rectangular $b$-metric space $(X, d)$ is *complete* if every Cauchy sequence in $(X, d)$
converges to some limit in $X$. -/
@[expose] def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a

/-- Definitional unfolding of `PaperLib.BRectangularMetric.IsComplete`. -/
lemma isComplete_def (d : X → X → ℝ) :
    IsComplete d = (∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.IsComplete`. -/
@[grind =] lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a := Iff.rfl

/-- `PaperLib.BRectangularMetric.ConvergesTo` agrees identically with
`PaperLib.RectangularMetric.ConvergesTo`. -/
@[grind =] theorem convergesTo_iff_rectangularMetric {d : X → X → ℝ} {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ RectangularMetric.ConvergesTo d u a := Iff.rfl

/-- `PaperLib.BRectangularMetric.IsCauchySeq` agrees identically with
`PaperLib.RectangularMetric.IsCauchySeq`. -/
@[grind =] theorem isCauchySeq_iff_rectangularMetric {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔ RectangularMetric.IsCauchySeq d u := Iff.rfl

/-- `PaperLib.BRectangularMetric.IsComplete` agrees identically with
`PaperLib.RectangularMetric.IsComplete`. -/
@[grind =] theorem isComplete_iff_rectangularMetric {d : X → X → ℝ} :
    IsComplete d ↔ RectangularMetric.IsComplete d := Iff.rfl

/-- `PaperLib.BRectangularMetric.ConvergesTo` agrees identically with `BMetric.ConvergesTo`. -/
@[grind =] theorem convergesTo_iff_bMetric {d : X → X → ℝ} {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ BMetric.ConvergesTo d u a := Iff.rfl

/-- `PaperLib.BRectangularMetric.IsCauchySeq` agrees identically with `BMetric.IsCauchySeq`. -/
@[grind =] theorem isCauchySeq_iff_bMetric {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔ BMetric.IsCauchySeq d u := Iff.rfl

/-- `PaperLib.BRectangularMetric.IsComplete` agrees identically with `BMetric.IsComplete`. -/
@[grind =] theorem isComplete_iff_bMetric {d : X → X → ℝ} :
    IsComplete d ↔ BMetric.IsComplete d := Iff.rfl

/-- On a metric space, `PaperLib.BRectangularMetric.ConvergesTo dist u a` agrees with topological
convergence `Tendsto u atTop (nhds a)`. -/
theorem convergesTo_dist_iff [MetricSpace X] {u : ℕ → X} {a : X} :
    ConvergesTo (dist : X → X → ℝ) u a ↔ Tendsto u atTop (nhds a) :=
  RectangularMetric.convergesTo_dist_iff

/-- On a metric space, `PaperLib.BRectangularMetric.IsCauchySeq dist u` agrees with
`CauchySeq u`. -/
theorem isCauchySeq_dist_iff [MetricSpace X] {u : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) u ↔ CauchySeq u :=
  RectangularMetric.isCauchySeq_dist_iff

/-- On a metric space, `PaperLib.BRectangularMetric.IsComplete dist` agrees with
`CompleteSpace X`. -/
theorem isComplete_dist_iff [MetricSpace X] :
    IsComplete (dist : X → X → ℝ) ↔ CompleteSpace X :=
  RectangularMetric.isComplete_dist_iff

/-- $\varepsilon$-$N$ characterization of sequential convergence in a rectangular $b$-metric
space. -/
theorem IsRectangularBMetric.convergesTo_iff_eps {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) a < ε :=
  RectangularBMetric.IsRectangularBMetric.convergesTo_iff_eps hd

/-- Every constant sequence converges to its constant value in a rectangular $b$-metric space. -/
theorem IsRectangularBMetric.convergesTo_const {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (c : X) : ConvergesTo d (fun _ ↦ c) c :=
  RectangularBMetric.IsRectangularBMetric.convergesTo_const hd c

/-- Any sequence eventually equal to $a$ converges to $a$ in a rectangular $b$-metric space. -/
theorem IsRectangularBMetric.convergesTo_of_eventually_eq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} {a : X} (h : ∀ᶠ n in atTop, u n = a) :
    ConvergesTo d u a :=
  (hd.convergesTo_const a).congr' (h.mono fun _ hn ↦ congrArg (fun x ↦ d x a) hn.symm)

/-- Shifting a sequence by $k$ steps preserves convergence in $(X, d)$. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a) (k : ℕ) :
    ConvergesTo d (fun n ↦ u (n + k)) a :=
  hu.comp (tendsto_add_atTop_nat k)

/-- Every subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$ of a
convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ConvergesTo d (fun k ↦ u (φ k)) a :=
  hu.comp hφ

/-- Every strictly monotone subsequence of a convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq_strictMono {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ConvergesTo d (fun k ↦ u (φ k)) a :=
  hu.subseq hφ.tendsto_atTop

/-- Every constant sequence in a rectangular $b$-metric space is Cauchy. -/
theorem IsRectangularBMetric.isCauchySeq_const {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (c : X) : IsCauchySeq d (fun _ ↦ c) :=
  RectangularBMetric.IsRectangularBMetric.isCauchySeq_const hd c

/-- Shifting a Cauchy sequence by $k$ steps preserves Cauchyness in $(X, d)$. -/
theorem IsCauchySeq.shift {d : X → X → ℝ} {u : ℕ → X} (hu : IsCauchySeq d u) (k : ℕ) :
    IsCauchySeq d (fun n ↦ u (n + k)) :=
  RectangularMetric.IsCauchySeq.shift hu k

/-- Every strictly monotone subsequence of a Cauchy sequence in $(X, d)$ is Cauchy. -/
theorem IsCauchySeq.subseq_strictMono {d : X → X → ℝ} {u : ℕ → X} (hu : IsCauchySeq d u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsCauchySeq d (fun k ↦ u (φ k)) :=
  RectangularMetric.IsCauchySeq.subseq_strictMono hu hφ

/-- One-step displacements $d(u_n, u_{n+1})$ tend to $0$ along any Cauchy sequence in a
rectangular $b$-metric space. -/
theorem IsRectangularBMetric.tendsto_succ_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0) :=
  RectangularBMetric.IsRectangularBMetric.tendsto_succ_of_isCauchySeq hd hu

/-- Two-step displacements $d(u_n, u_{n+2})$ tend to $0$ along any Cauchy sequence in a
rectangular $b$-metric space. -/
theorem IsRectangularBMetric.tendsto_add_two_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    Tendsto (fun n ↦ d (u n) (u (n + 2))) atTop (nhds 0) :=
  RectangularBMetric.IsRectangularBMetric.tendsto_add_two_of_isCauchySeq hd hu

/-- A nonnegative real-valued function $f : X \to \mathbb{R}$ is *sequentially lower
semicontinuous* on $(X, d)$ if $(f(x) : \overline{\mathbb{R}}) \le \liminf_{n \to \infty}
(f(u_n) : \overline{\mathbb{R}})$ whenever $(u_n)$ converges to $x$ with respect to $d$. -/
@[expose] def IsSeqLowerSemicontinuous (d : X → X → ℝ) (f : X → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
    (f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop

/-- Definitional unfolding of `PaperLib.BRectangularMetric.IsSeqLowerSemicontinuous`. -/
lemma isSeqLowerSemicontinuous_def (d : X → X → ℝ) (f : X → ℝ) :
    IsSeqLowerSemicontinuous d f =
      ((∀ x, 0 ≤ f x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
        (f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.IsSeqLowerSemicontinuous`. -/
@[grind =] lemma isSeqLowerSemicontinuous_iff {d : X → X → ℝ} {f : X → ℝ} :
    IsSeqLowerSemicontinuous d f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
        (f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop := Iff.rfl

/-- Pointwise nonnegativity of a sequentially lower semicontinuous function on $(X, d)$. -/
lemma IsSeqLowerSemicontinuous.nonneg {d : X → X → ℝ} {f : X → ℝ}
    (hf : IsSeqLowerSemicontinuous d f) (x : X) : 0 ≤ f x := hf.1 x

/-- Extended-real $\liminf$ inequality for a sequentially lower semicontinuous function along a
convergent sequence. -/
lemma IsSeqLowerSemicontinuous.le_liminf {d : X → X → ℝ} {f : X → ℝ}
    (hf : IsSeqLowerSemicontinuous d f) {x : X} {u : ℕ → X} (hu : ConvergesTo d u x) :
    (f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop :=
  hf.2 x u hu

/-- If $f$ is sequentially lower semicontinuous on $(X, d)$, $u_n \to x$ in $(X, d)$, and
$f(u_n) \to L$ in $\mathbb{R}$, then $f(x) \le L$. -/
theorem IsSeqLowerSemicontinuous.le_of_tendsto {d : X → X → ℝ} {f : X → ℝ}
    (hf : IsSeqLowerSemicontinuous d f) {x : X} {u : ℕ → X} {L : ℝ}
    (hu : ConvergesTo d u x) (hL : Tendsto (fun n ↦ f (u n)) atTop (nhds L)) :
    f x ≤ L := by
  have hcoe : Tendsto (fun n ↦ (f (u n) : EReal)) atTop (nhds (L : EReal)) :=
    EReal.tendsto_coe.mpr hL
  have hle : (f x : EReal) ≤ (L : EReal) := by
    simpa [hcoe.liminf_eq] using hf.le_liminf hu
  exact EReal.coe_le_coe_iff.mp hle

/-- A nonnegative real-valued function $g : X \to \mathbb{R}$ is *sequentially upper
semicontinuous* on $(X, d)$ if $\limsup_{n \to \infty} (g(u_n) : \overline{\mathbb{R}}) \le
(g(x) : \overline{\mathbb{R}})$ whenever $(u_n)$ converges to $x$ with respect to $d$. -/
@[expose] def IsSeqUpperSemicontinuous (d : X → X → ℝ) (g : X → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
    limsup (fun n ↦ (g (u n) : EReal)) atTop ≤ (g x : EReal)

/-- Definitional unfolding of `PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous`. -/
lemma isSeqUpperSemicontinuous_def (d : X → X → ℝ) (g : X → ℝ) :
    IsSeqUpperSemicontinuous d g =
      ((∀ x, 0 ≤ g x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
        limsup (fun n ↦ (g (u n) : EReal)) atTop ≤ (g x : EReal)) := rfl

/-- Unfolding characterization of `PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous`. -/
@[grind =] lemma isSeqUpperSemicontinuous_iff {d : X → X → ℝ} {g : X → ℝ} :
    IsSeqUpperSemicontinuous d g ↔
      (∀ x, 0 ≤ g x) ∧ ∀ x (u : ℕ → X), ConvergesTo d u x →
        limsup (fun n ↦ (g (u n) : EReal)) atTop ≤ (g x : EReal) := Iff.rfl

/-- Pointwise nonnegativity of a sequentially upper semicontinuous function on $(X, d)$. -/
lemma IsSeqUpperSemicontinuous.nonneg {d : X → X → ℝ} {g : X → ℝ}
    (hg : IsSeqUpperSemicontinuous d g) (x : X) : 0 ≤ g x := hg.1 x

/-- Extended-real $\limsup$ inequality for a sequentially upper semicontinuous function along a
convergent sequence. -/
lemma IsSeqUpperSemicontinuous.limsup_le {d : X → X → ℝ} {g : X → ℝ}
    (hg : IsSeqUpperSemicontinuous d g) {x : X} {u : ℕ → X} (hu : ConvergesTo d u x) :
    limsup (fun n ↦ (g (u n) : EReal)) atTop ≤ (g x : EReal) :=
  hg.2 x u hu

/-- If $g$ is sequentially upper semicontinuous on $(X, d)$, $u_n \to x$ in $(X, d)$, and
$g(u_n) \to L$ in $\mathbb{R}$, then $L \le g(x)$. -/
theorem IsSeqUpperSemicontinuous.ge_of_tendsto {d : X → X → ℝ} {g : X → ℝ}
    (hg : IsSeqUpperSemicontinuous d g) {x : X} {u : ℕ → X} {L : ℝ}
    (hu : ConvergesTo d u x) (hL : Tendsto (fun n ↦ g (u n)) atTop (nhds L)) :
    L ≤ g x := by
  have hcoe : Tendsto (fun n ↦ (g (u n) : EReal)) atTop (nhds (L : EReal)) :=
    EReal.tendsto_coe.mpr hL
  have hle : (L : EReal) ≤ (g x : EReal) := by
    simpa [hcoe.limsup_eq] using hg.limsup_le hu
  exact EReal.coe_le_coe_iff.mp hle

/-- On any metric space $(X, \mathrm{dist})$, `IsSeqLowerSemicontinuous dist f` is equivalent to
pointwise nonnegativity of $f$ together with topological `LowerSemicontinuous f`. -/
theorem isSeqLowerSemicontinuous_dist_iff [MetricSpace X] {f : X → ℝ} :
    IsSeqLowerSemicontinuous (dist : X → X → ℝ) f ↔
      (∀ x, 0 ≤ f x) ∧ LowerSemicontinuous f := by
  refine and_congr_right fun _ ↦ ⟨fun hseq ↦ ?_, fun hlsc x u hu ↦ ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    refine IsSeqClosed.isClosed fun u x hum hux ↦ ?_
    have hle : liminf (fun n ↦ (f (u n) : EReal)) atTop ≤ (c : EReal) :=
      liminf_le_of_frequently_le
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hum n)).frequently
    exact EReal.coe_le_coe_iff.mp ((hseq x u (convergesTo_dist_iff.mpr hux)).trans hle)
  · have hux : Tendsto u atTop (nhds x) := convergesTo_dist_iff.mp hu
    by_contra! hlt
    obtain ⟨c, hclt, hcfx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hlt_fx : c < f x := EReal.coe_lt_coe_iff.mp hcfx
    have hev : ∀ᶠ n in atTop, (c : EReal) ≤ (f (u n) : EReal) :=
      (hux.eventually (hlsc x c hlt_fx)).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le
    exact not_le_of_gt hclt (le_liminf_of_le (by isBoundedDefault) hev)

/-- On any metric space $(X, \mathrm{dist})$, `IsSeqUpperSemicontinuous dist g` is equivalent to
pointwise nonnegativity of $g$ together with topological `UpperSemicontinuous g`. -/
theorem isSeqUpperSemicontinuous_dist_iff [MetricSpace X] {g : X → ℝ} :
    IsSeqUpperSemicontinuous (dist : X → X → ℝ) g ↔
      (∀ x, 0 ≤ g x) ∧ UpperSemicontinuous g := by
  refine and_congr_right fun _ ↦ ⟨fun hseq ↦ ?_, fun husc x u hu ↦ ?_⟩
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    refine IsSeqClosed.isClosed fun u x hum hux ↦ ?_
    have hge : (c : EReal) ≤ limsup (fun n ↦ (g (u n) : EReal)) atTop :=
      le_limsup_of_frequently_le
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hum n)).frequently
    exact EReal.coe_le_coe_iff.mp (hge.trans (hseq x u (convergesTo_dist_iff.mpr hux)))
  · have hux : Tendsto u atTop (nhds x) := convergesTo_dist_iff.mp hu
    by_contra! hgt
    obtain ⟨c, hgx_lt, hlt_c⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    have hgx : g x < c := EReal.coe_lt_coe_iff.mp hgx_lt
    have hev : ∀ᶠ n in atTop, (g (u n) : EReal) ≤ (c : EReal) :=
      (hux.eventually (husc x c hgx)).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le
    exact not_le_of_gt hlt_c (limsup_le_of_le (by isBoundedDefault) hev)

private lemma exists_frequently_eq_of_finite [Finite X] (u : ℕ → X) :
    ∃ a : X, ∃ᶠ n in atTop, u n = a := by
  by_contra hnone
  push Not at hnone
  rcases (eventually_all.mpr hnone).exists with ⟨n, hn⟩
  exact hn (u n) rfl

/-- On a finite rectangular $b$-metric space, every sequence converging to $a$ is eventually equal
to $a$. -/
theorem IsRectangularBMetric.eventually_eq_of_convergesTo_of_finite [Finite X] {s : ℝ}
    {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X} {a : X}
    (hu : ConvergesTo d u a) : ∀ᶠ n in atTop, u n = a := by
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases (hd.convergesTo_iff_eps.mp hu) (d x a) (hd.pos_of_ne hxa) with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn hun ↦ lt_irrefl _ (hun ▸ hN n hn)⟩
  exact (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl

/-- On a finite rectangular $b$-metric space, every Cauchy sequence is eventually constant. -/
theorem IsRectangularBMetric.eventually_const_of_isCauchySeq_of_finite [Finite X] {s : ℝ}
    {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    ∃ a : X, ∀ᶠ n in atTop, u n = a := by
  rcases exists_frequently_eq_of_finite u with ⟨a, ha⟩
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases hu (d a x) (hd.pos_of_ne hxa.symm) with ⟨N, hN⟩
    rcases (frequently_atTop.mp ha) N with ⟨m, hm, hum⟩
    refine eventually_atTop.mpr ⟨N, fun n hn hun ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [hum, hun] at hlt
    exact lt_irrefl _ hlt
  exact ⟨a, (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl⟩

/-- Every finite rectangular $b$-metric space is complete. -/
theorem IsRectangularBMetric.isComplete_of_finite [Finite X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) : IsComplete d := fun _ hu ↦
  let ⟨a, ha⟩ := hd.eventually_const_of_isCauchySeq_of_finite hu
  ⟨a, hd.convergesTo_of_eventually_eq ha⟩

/-- In any rectangular $b$-metric space (for every coefficient $s \ge 1$), limits of *Cauchy*
sequences are unique: if $(u_n)$ is Cauchy and converges to both $a$ and $b$, then $a = b$. -/
theorem IsRectangularBMetric.convergesTo_unique_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} {a b : X} (hc : IsCauchySeq d u)
    (ha : ConvergesTo d u a) (hb : ConvergesTo d u b) : a = b := by
  by_contra hab
  have hpos : 0 < d a b := hd.pos_of_ne hab
  have hspos : 0 < s := hd.pos
  have hε : 0 < d a b / (4 * s) := div_pos hpos (by positivity)
  have hε_lt : d a b / (4 * s) < d a b := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hd.one_le]
  rcases (hd.convergesTo_iff_eps.mp ha) (d a b / (4 * s)) hε with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hb) (d a b / (4 * s)) hε with ⟨N₂, hN₂⟩
  rcases hc (d a b / (4 * s)) hε with ⟨N₃, hN₃⟩
  let N := max (max N₁ N₂) N₃
  have hN_ge₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_left _ N₃)
  have hN_ge₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_left _ N₃)
  have hN_ge₃ : N₃ ≤ N := le_max_right _ N₃
  have hne_a : ∀ k ≥ N, u k ≠ a := fun k hk heq ↦ by
    have hlt := hN₂ k (hN_ge₂.trans hk); rw [heq] at hlt; linarith
  have hne_b : ∀ k ≥ N, u k ≠ b := fun k hk heq ↦ by
    have hlt := hN₁ k (hN_ge₁.trans hk); rw [heq, hd.symm b a] at hlt; linarith
  by_cases hex : ∃ n ≥ N, u n ≠ u N
  · rcases hex with ⟨n, hn, hne⟩
    have hrect := hd.rect (hne_a N le_rfl) (hne_b N le_rfl) (hne_a n hn) (hne_b n hn) hne.symm
    rw [hd.symm a (u N)] at hrect
    have hsum : d (u N) a + d (u N) (u n) + d (u n) b < 3 * (d a b / (4 * s)) := by
      linarith [hN₁ N hN_ge₁, hN₃ N hN_ge₃ n (hN_ge₃.trans hn), hN₂ n (hN_ge₂.trans hn)]
    have hmul : s * (d (u N) a + d (u N) (u n) + d (u n) b) < s * (3 * (d a b / (4 * s))) :=
      mul_lt_mul_of_pos_left hsum hspos
    have hsimp : s * (3 * (d a b / (4 * s))) = (3 / 4 : ℝ) * d a b := by
      field_simp [hspos.ne']
    linarith
  · push Not at hex
    rcases (hd.convergesTo_iff_eps.mp ha) (d (u N) a) (hd.pos_of_ne (hne_a N le_rfl)) with ⟨M, hM⟩
    have hlt := hM (max N M) (le_max_right N M)
    rw [hex (max N M) (le_max_left N M)] at hlt
    exact lt_irrefl _ hlt

end Sequences

/-! ### Roshan–Parvaneh–Kadelburg–Hussain Asymptotic Distortion Bounds -/

section Distortion

variable {X : Type*}

private lemma bounded_and_liminf_limsup_sandwich {w : ℕ → ℝ} {A B : ℝ}
    (hw_nonneg : ∀ n, 0 ≤ w n)
    (hlow : ∀ ε > 0, ∀ᶠ n in atTop, A - ε ≤ w n)
    (hhigh : ∀ ε > 0, ∀ᶠ n in atTop, w n ≤ B + ε) :
    IsBoundedUnder (· ≤ ·) atTop w ∧ IsCoboundedUnder (· ≤ ·) atTop w ∧
      IsBoundedUnder (· ≥ ·) atTop w ∧ IsCoboundedUnder (· ≥ ·) atTop w ∧
      A ≤ liminf w atTop ∧ liminf w atTop ≤ limsup w atTop ∧ limsup w atTop ≤ B := by
  have hb_le : IsBoundedUnder (· ≤ ·) atTop w :=
    isBoundedUnder_of_eventually_le (hhigh 1 zero_lt_one)
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop w :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hw_nonneg)
  have hc_le : IsCoboundedUnder (· ≤ ·) atTop w := hb_ge.isCoboundedUnder_le
  have hc_ge : IsCoboundedUnder (· ≥ ·) atTop w := hb_le.isCoboundedUnder_ge
  refine ⟨hb_le, hc_le, hb_ge, hc_ge, ?_, liminf_le_limsup hb_le hb_ge, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [le_liminf_of_le hc_ge (hlow ε hε)]
  · exact le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hc_le (hhigh ε hε)

/-- **Roshan–Parvaneh–Kadelburg–Hussain two-sequence asymptotic distortion bound**: if $u_n \to x$
and $v_n \to y$ with $x \ne y$, $u_n \ne x$, $v_n \ne y$ for all $n$, and $u_n \ne v_n$
eventually, then $(d(u_n, v_n))_{n \in \mathbb{N}}$ is bounded and cobounded and satisfies
$\frac{1}{s}d(x, y) \le \liminf d(u_n, v_n) \le \limsup d(u_n, v_n) \le s\,d(x, y)$. -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo d u x) (hv : ConvergesTo d v y) (hxy : x ≠ y)
    (hux : ∀ n, u n ≠ x) (hvy : ∀ n, v n ≠ y) (huv : ∀ᶠ n in atTop, u n ≠ v n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      d x y / s ≤ liminf (fun n ↦ d (u n) (v n)) atTop ∧
      liminf (fun n ↦ d (u n) (v n)) atTop ≤ limsup (fun n ↦ d (u n) (v n)) atTop ∧
      limsup (fun n ↦ d (u n) (v n)) atTop ≤ s * d x y := by
  have hspos : 0 < s := hd.pos
  have hdxy : 0 < d x y := hd.pos_of_ne hxy
  have huy_ev : ∀ᶠ n in atTop, u n ≠ y := by
    rcases (hd.convergesTo_iff_eps.mp hu) (d x y) hdxy with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn heq ↦ by
      have hlt := hN n hn; rw [heq, hd.symm y x] at hlt; exact lt_irrefl _ hlt⟩
  have hvx_ev : ∀ᶠ n in atTop, v n ≠ x := by
    rcases (hd.convergesTo_iff_eps.mp hv) (d x y) hdxy with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn heq ↦ by
      have hlt := hN n hn; rw [heq] at hlt; exact lt_irrefl _ hlt⟩
  refine bounded_and_liminf_limsup_sandwich (fun n ↦ hd.nonneg (u n) (v n))
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · rcases (hd.convergesTo_iff_eps.mp hu) (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hv) (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
    filter_upwards [huv, huy_ev, hvx_ev, eventually_ge_atTop N₁, eventually_ge_atTop N₂]
      with n hne_uv hne_uy hne_vx hn₁ hn₂
    have hrect : d x y ≤ s * (d x (u n) + d (u n) (v n) + d (v n) y) :=
      hd.rect (hux n) hne_uy hne_vx (hvy n) hne_uv
    rw [hd.symm x (u n)] at hrect
    linarith [(div_le_iff₀' hspos).mpr hrect, hN₁ n hn₁, hN₂ n hn₂]
  · have hδ : 0 < ε / (2 * s) := div_pos hε (by positivity)
    rcases (hd.convergesTo_iff_eps.mp hu) (ε / (2 * s)) hδ with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hv) (ε / (2 * s)) hδ with ⟨N₂, hN₂⟩
    filter_upwards [huv, huy_ev, hvx_ev, eventually_ge_atTop N₁, eventually_ge_atTop N₂]
      with n _ hne_uy hne_vx hn₁ hn₂
    have hrect : d (u n) (v n) ≤ s * (d (u n) x + d x y + d y (v n)) :=
      hd.rect (hux n).symm hne_vx.symm hne_uy.symm (hvy n).symm hxy
    rw [hd.symm y (v n)] at hrect
    have hmul : s * (d (u n) x + d x y + d (v n) y) ≤ s * (d x y + 2 * (ε / (2 * s))) :=
      mul_le_mul_of_nonneg_left (by linarith [hN₁ n hn₁, hN₂ n hn₂]) hspos.le
    have hsimp : s * (d x y + 2 * (ε / (2 * s))) = s * d x y + ε := by field_simp [hspos.ne']
    linarith

/-- Two Cauchy sequences in a rectangular $b$-metric space converging to distinct limits $x \ne y$
are automatically eventually separated ($u_n \ne v_n$ eventually). -/
theorem IsRectangularBMetric.eventually_ne_of_isCauchySeq_of_convergesTo_ne
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u v : ℕ → X} {x y : X}
    (hcu : IsCauchySeq d u) (hu : ConvergesTo d u x) (hv : ConvergesTo d v y) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, u n ≠ v n := by
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  simp only [not_ne_iff] at hfreq
  rcases extraction_of_frequently_atTop hfreq with ⟨φ, hφ, heq⟩
  have hsub_y : ConvergesTo d (fun k ↦ u (φ k)) y :=
    (hv.subseq_strictMono hφ).congr'
      (Eventually.of_forall fun k ↦ congrArg (fun z ↦ d z y) (heq k).symm)
  exact hxy (hd.convergesTo_unique_of_isCauchySeq
    (hcu.subseq_strictMono hφ) (hu.subseq_strictMono hφ) hsub_y)

/-- Specialization of the two-sequence asymptotic distortion bound to Cauchy sequences $(u_n)$ and
$(v_n)$, where eventual separation $u_n \ne v_n$ holds automatically. -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u v : ℕ → X} {x y : X}
    (hcu : IsCauchySeq d u) (hu : ConvergesTo d u x) (hv : ConvergesTo d v y)
    (hxy : x ≠ y) (hux : ∀ n, u n ≠ x) (hvy : ∀ n, v n ≠ y) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) (v n)) ∧
      d x y / s ≤ liminf (fun n ↦ d (u n) (v n)) atTop ∧
      liminf (fun n ↦ d (u n) (v n)) atTop ≤ limsup (fun n ↦ d (u n) (v n)) atTop ∧
      limsup (fun n ↦ d (u n) (v n)) atTop ≤ s * d x y :=
  hd.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo hu hv hxy hux hvy
    (hd.eventually_ne_of_isCauchySeq_of_convergesTo_ne hcu hu hv hxy)

/-- **Sharpness of eventual separation**: on `Bool ⊕ ℕ` equipped with
`PaperLib.RectangularMetric.nonHausdorffDist` ($s = 1$), the sequences
$u_n = v_n = \mathrm{inr}(n)$ converge to $x = \mathrm{inl}(\mathrm{false})$ and
$y = \mathrm{inl}(\mathrm{true})$ with $x \ne y$, $u_n \ne x$, and $v_n \ne y$ for all $n$, yet
$\liminf_{n \to \infty} d(u_n, v_n) = 0 < 1 = d(x, y) / 1$. -/
theorem exists_not_dist_div_le_liminf_without_eventually_ne :
    let d := RectangularMetric.nonHausdorffDist
    let x : Bool ⊕ ℕ := Sum.inl false
    let y : Bool ⊕ ℕ := Sum.inl true
    let u : ℕ → Bool ⊕ ℕ := Sum.inr
    let v : ℕ → Bool ⊕ ℕ := Sum.inr
    IsRectangularBMetric 1 d ∧ ConvergesTo d u x ∧ ConvergesTo d v y ∧ x ≠ y ∧
      (∀ n, u n ≠ x) ∧ (∀ n, v n ≠ y) ∧
      liminf (fun n ↦ d (u n) (v n)) atTop = 0 ∧
      liminf (fun n ↦ d (u n) (v n)) atTop < d x y / 1 := by
  dsimp only
  refine ⟨isRectangularBMetric_one_iff.mpr RectangularMetric.isRectangularMetric_nonHausdorffDist,
    RectangularMetric.convergesTo_nonHausdorffDist_false,
    RectangularMetric.convergesTo_nonHausdorffDist_true, by decide,
    fun _ ↦ Sum.inr_ne_inl, fun _ ↦ Sum.inr_ne_inl, by simp, by simp⟩

/-- **One-sequence Cauchy asymptotic distortion bound**: if $(u_n)$ is an injective Cauchy sequence
in $(X, d)$ converging to $x$ and $x \ne y$, then $(d(u_n, y))_{n \in \mathbb{N}}$ is bounded and
cobounded and satisfies
$\frac{1}{s}d(x, y) \le \liminf d(u_n, y) \le \limsup d(u_n, y) \le s\,d(x, y)$. -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X} {x y : X}
    (hc : IsCauchySeq d u) (hinj : Function.Injective u) (hu : ConvergesTo d u x) (hxy : x ≠ y) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) y) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (u n) y) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) y) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (u n) y) ∧
      d x y / s ≤ liminf (fun n ↦ d (u n) y) atTop ∧
      liminf (fun n ↦ d (u n) y) atTop ≤ limsup (fun n ↦ d (u n) y) atTop ∧
      limsup (fun n ↦ d (u n) y) atTop ≤ s * d x y := by
  have hspos : 0 < s := hd.pos
  have hux_ev : ∀ᶠ n in atTop, u n ≠ x := by
    by_cases hex : ∃ k, u k = x
    · rcases hex with ⟨k, rfl⟩
      exact eventually_atTop.mpr ⟨k + 1, fun n hn h ↦ by have := hinj h; omega⟩
    · push Not at hex; exact Eventually.of_forall hex
  have huy_ev : ∀ᶠ n in atTop, u n ≠ y := by
    by_cases hex : ∃ k, u k = y
    · rcases hex with ⟨k, rfl⟩
      exact eventually_atTop.mpr ⟨k + 1, fun n hn h ↦ by have := hinj h; omega⟩
    · push Not at hex; exact Eventually.of_forall hex
  have hux1_ev : ∀ᶠ n in atTop, u (n + 1) ≠ x := (tendsto_add_atTop_nat 1).eventually hux_ev
  have huy1_ev : ∀ᶠ n in atTop, u (n + 1) ≠ y := (tendsto_add_atTop_nat 1).eventually huy_ev
  have hstep : Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0) :=
    hd.tendsto_succ_of_isCauchySeq hc
  have hu1 : ConvergesTo d (fun n ↦ u (n + 1)) x := hu.shift 1
  refine bounded_and_liminf_limsup_sandwich (fun n ↦ hd.nonneg (u n) y)
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · rcases (Metric.tendsto_atTop.mp hstep) (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hu1) (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
    filter_upwards [hux_ev, huy_ev, hux1_ev, huy1_ev, eventually_ge_atTop N₁,
      eventually_ge_atTop N₂] with n huxn huyn hux1 huy1 hn₁ hn₂
    have hrect : d x y ≤ s * (d x (u (n + 1)) + d (u (n + 1)) (u n) + d (u n) y) :=
      hd.rect hux1 huy1 huxn huyn (hinj.ne (Nat.succ_ne_self n))
    rw [hd.symm x (u (n + 1)), hd.symm (u (n + 1)) (u n)] at hrect
    have hst : d (u n) (u (n + 1)) < ε / 2 := by
      have h := hN₁ n hn₁
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
    linarith [(div_le_iff₀' hspos).mpr hrect, hN₂ n hn₂]
  · have hδ : 0 < ε / (2 * s) := div_pos hε (by positivity)
    rcases (Metric.tendsto_atTop.mp hstep) (ε / (2 * s)) hδ with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hu1) (ε / (2 * s)) hδ with ⟨N₂, hN₂⟩
    filter_upwards [hux_ev, huy_ev, hux1_ev, huy1_ev, eventually_ge_atTop N₁,
      eventually_ge_atTop N₂] with n huxn _ hux1 huy1 hn₁ hn₂
    have hrect : d (u n) y ≤ s * (d (u n) (u (n + 1)) + d (u (n + 1)) x + d x y) :=
      hd.rect (hinj.ne (Nat.succ_ne_self n)) huy1 huxn.symm hxy hux1
    have hst : d (u n) (u (n + 1)) < ε / (2 * s) := by
      have h := hN₁ n hn₁
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
    have hmul : s * (d (u n) (u (n + 1)) + d (u (n + 1)) x + d x y) ≤
        s * (d x y + 2 * (ε / (2 * s))) :=
      mul_le_mul_of_nonneg_left (by linarith [hN₂ n hn₂]) hspos.le
    have hsimp : s * (d x y + 2 * (ε / (2 * s))) = s * d x y + ε := by field_simp [hspos.ne']
    linarith

/-- Bolzano–Weierstrass subsequence extraction for the one-sequence Cauchy distortion bound: there
exist $L \in [\frac{1}{s}d(x, y), s\,d(x, y)]$ and a strictly monotone $\varphi : \mathbb{N} \to
\mathbb{N}$ such that $d(u_{\varphi(k)}, y) \to L$. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X} {x y : X}
    (hc : IsCauchySeq d u) (hinj : Function.Injective u) (hu : ConvergesTo d u x) (hxy : x ≠ y) :
    ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ d (u (φ k)) y) atTop (nhds L) ∧
      d x y / s ≤ L ∧ L ≤ s * d x y := by
  have hmain := hd.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective hc hinj hu hxy
  rcases hmain.1.eventually_le with ⟨B, hB⟩
  have hmem : ∀ᶠ n in atTop, d (u n) y ∈ Icc (0 : ℝ) B :=
    hB.mono fun n hn ↦ ⟨hd.nonneg (u n) y, hn⟩
  rcases isCompact_Icc.tendsto_subseq' hmem.frequently with ⟨L, _, φ, hφ, htend⟩
  have hsub := hd.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective
    (hc.subseq_strictMono hφ) (hinj.comp hφ.injective) (hu.subseq_strictMono hφ) hxy
  have hliminf : liminf (fun k ↦ d (u (φ k)) y) atTop = L := htend.liminf_eq
  have hlimsup : limsup (fun k ↦ d (u (φ k)) y) atTop = L := htend.limsup_eq
  exact ⟨L, φ, hφ, htend, by linarith [hsub.2.2.2.2.1], by linarith [hsub.2.2.2.2.2.2]⟩

end Distortion

/-! ### Kari–Rossafi–Marhrani–Aamri Non-Cauchy Subsequence Extraction -/

section NonCauchy

variable {X : Type*}

/-- **Kari–Rossafi–Marhrani–Aamri non-Cauchy subsequence extraction**: if $(u_n)$ is an injective
non-Cauchy sequence in a rectangular $b$-metric space $(X, d)$ satisfying $d(u_n, u_{n+1}) \to 0$
and $d(u_n, u_{n+2}) \to 0$, then there exist $\varepsilon > 0$, strictly increasing index
sequences $m, n : \mathbb{N} \to \mathbb{N}$ with $k < m(k)$ and $m(k) + 3 \le n(k)$, and limits
$L_1, L_2, L_3 \in [\varepsilon, s\varepsilon]$ and $L_4 \in [\varepsilon / s, s^2 \varepsilon]$
along $(m(k), n(k))$, $(n(k), m(k)+1)$, $(m(k), n(k)+1)$, and $(m(k)+1, n(k)+1)$. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X}
    (hinj : Function.Injective u)
    (hstep1 : Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0))
    (hstep2 : Tendsto (fun n ↦ d (u n) (u (n + 2))) atTop (nhds 0))
    (hnc : ¬ IsCauchySeq d u) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ) (L₁ L₂ L₃ L₄ : ℝ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, k < m k ∧ m k + 3 ≤ n k) ∧
      Tendsto (fun k ↦ d (u (m k)) (u (n k))) atTop (nhds L₁) ∧
      Tendsto (fun k ↦ d (u (n k)) (u (m k + 1))) atTop (nhds L₂) ∧
      Tendsto (fun k ↦ d (u (m k)) (u (n k + 1))) atTop (nhds L₃) ∧
      Tendsto (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop (nhds L₄) ∧
      (ε ≤ L₁ ∧ L₁ ≤ s * ε) ∧ (ε ≤ L₂ ∧ L₂ ≤ s * ε) ∧
      (ε ≤ L₃ ∧ L₃ ≤ s * ε) ∧ (ε / s ≤ L₄ ∧ L₄ ≤ s ^ 2 * ε) := by
  classical
  have hs1 : 1 ≤ s := hd.one_le
  have hspos : 0 < s := hd.pos
  rw [isCauchySeq_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨ε₀, hε₀, hfar⟩
  have hfar_lt : ∀ K : ℕ, ∃ i ≥ K, ∃ j > i, ε₀ ≤ d (u i) (u j) := fun K ↦ by
    rcases hfar K with ⟨i, hi, j, hj, hij⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨i, hi, j, hlt, hij⟩
    · rw [hd.self] at hij; linarith
    · exact ⟨j, hj, i, hgt, hd.symm (u i) (u j) ▸ hij⟩
  rcases (Metric.tendsto_atTop.mp hstep1) ε₀ hε₀ with ⟨K₁, hK₁⟩
  rcases (Metric.tendsto_atTop.mp hstep2) ε₀ hε₀ with ⟨K₂, hK₂⟩
  let K₀ := max K₁ K₂
  have hd1_lt : ∀ i ≥ K₀, d (u i) (u (i + 1)) < ε₀ := fun i hi ↦ by
    have h := hK₁ i ((le_max_left K₁ K₂).trans hi)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have hd2_lt : ∀ i ≥ K₀, d (u i) (u (i + 2)) < ε₀ := fun i hi ↦ by
    have h := hK₂ i ((le_max_right K₁ K₂).trans hi)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have hstep_pair : ∀ B : ℕ, ∃ p : ℕ × ℕ,
      B ≤ p.1 ∧ p.1 + 3 ≤ p.2 ∧ ε₀ ≤ d (u p.1) (u p.2) ∧
      ∀ j, p.1 < j → j < p.2 → d (u p.1) (u j) < ε₀ := fun B ↦ by
    rcases hfar_lt (max B (K₀ + 1)) with ⟨i, hi, j₀, hij₀, hge₀⟩
    have hiB : B ≤ i := (le_max_left B (K₀ + 1)).trans hi
    have hiK : K₀ + 1 ≤ i := (le_max_right B (K₀ + 1)).trans hi
    have hex_j : ∃ j, i < j ∧ ε₀ ≤ d (u i) (u j) := ⟨j₀, hij₀, hge₀⟩
    let j := Nat.find hex_j
    have hj_spec : i < j ∧ ε₀ ≤ d (u i) (u j) := Nat.find_spec hex_j
    have hj_min : ∀ r < j, i < r → d (u i) (u r) < ε₀ := fun r hr hir ↦ by
      by_contra hnot
      exact Nat.find_min hex_j hr ⟨hir, le_of_not_gt hnot⟩
    have hij3 : i + 3 ≤ j := by
      by_contra hlt3
      have hcases : j = i + 1 ∨ j = i + 2 := by omega
      rcases hcases with hj1 | hj2
      · have hle := hj_spec.2; rw [hj1] at hle; linarith [hd1_lt i (by omega)]
      · have hle := hj_spec.2; rw [hj2] at hle; linarith [hd2_lt i (by omega)]
    exact ⟨(i, j), hiB, hij3, hj_spec.2, fun r hir hrj ↦ hj_min r hrj hir⟩
  choose nextPair hnext_ge hnext_gap hnext_eps hnext_min using hstep_pair
  let pairSeq : ℕ → ℕ × ℕ := fun k ↦
    Nat.rec (nextPair (K₀ + 1)) (fun _ prev ↦ nextPair (prev.2 + 1)) k
  let m₀ : ℕ → ℕ := fun k ↦ (pairSeq k).1
  let n₀ : ℕ → ℕ := fun k ↦ (pairSeq k).2
  have hm₀_succ : ∀ k, m₀ (k + 1) = (nextPair (n₀ k + 1)).1 := fun _ ↦ rfl
  have hn₀_succ : ∀ k, n₀ (k + 1) = (nextPair (n₀ k + 1)).2 := fun _ ↦ rfl
  have hn_lt_m_succ : ∀ k, n₀ k < m₀ (k + 1) := fun k ↦ by
    rw [hm₀_succ k]; exact hnext_ge (n₀ k + 1)
  have hpair_props : ∀ k, K₀ + 1 ≤ m₀ k ∧ m₀ k + 3 ≤ n₀ k ∧ ε₀ ≤ d (u (m₀ k)) (u (n₀ k)) ∧
      ∀ j, m₀ k < j → j < n₀ k → d (u (m₀ k)) (u j) < ε₀ := by
    intro k
    induction k with
    | zero =>
      exact ⟨hnext_ge (K₀ + 1), hnext_gap (K₀ + 1), hnext_eps (K₀ + 1), hnext_min (K₀ + 1)⟩
    | succ k ih =>
      have hlt : n₀ k < m₀ (k + 1) := hn_lt_m_succ k
      have hmK : K₀ + 1 ≤ m₀ (k + 1) := by have := ih.1; have := ih.2.1; omega
      rw [hm₀_succ k, hn₀_succ k] at *
      exact ⟨hmK, hnext_gap (n₀ k + 1), hnext_eps (n₀ k + 1), hnext_min (n₀ k + 1)⟩
  have hm₀_strict : StrictMono m₀ := strictMono_nat_of_lt_succ fun k ↦ by
    have := (hpair_props k).2.1; have := hn_lt_m_succ k; omega
  have hn₀_strict : StrictMono n₀ := strictMono_nat_of_lt_succ fun k ↦ by
    have := hn_lt_m_succ k; have := (hpair_props (k + 1)).2.1; omega
  have hk_lt_m₀ : ∀ k, k < m₀ k := by
    intro k
    induction k with
    | zero => have := (hpair_props 0).1; omega
    | succ k ih =>
      have hlt : m₀ k < m₀ (k + 1) := hm₀_strict (Nat.lt_succ_self k)
      omega
  have ha₁_bdd : ∀ k, d (u (m₀ k)) (u (n₀ k)) ≤ 3 * s * ε₀ := fun k ↦ by
    rcases hpair_props k with ⟨hmK, hgap, _, hmin⟩
    have hsub1 : d (u (m₀ k)) (u (n₀ k - 2)) < ε₀ := hmin (n₀ k - 2) (by omega) (by omega)
    have hsub2 : d (u (n₀ k - 2)) (u (n₀ k - 1)) < ε₀ := by
      have heq : n₀ k - 1 = (n₀ k - 2) + 1 := by omega
      rw [heq]; exact hd1_lt (n₀ k - 2) (by omega)
    have hsub3 : d (u (n₀ k - 1)) (u (n₀ k)) < ε₀ := by
      have heq : n₀ k = (n₀ k - 1) + 1 := by omega
      rw [heq]; exact hd1_lt (n₀ k - 1) (by omega)
    have hrect : d (u (m₀ k)) (u (n₀ k)) ≤
        s * (d (u (m₀ k)) (u (n₀ k - 2)) + d (u (n₀ k - 2)) (u (n₀ k - 1)) +
          d (u (n₀ k - 1)) (u (n₀ k))) :=
      hd.rect (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
        (hinj.ne (by omega)) (hinj.ne (by omega))
    nlinarith
  let M : ℝ := s * (3 * s + 2) * ε₀
  have h3s_le_M : 3 * s * ε₀ ≤ M := by
    have h1 : (3 : ℝ) ≤ 3 * s + 2 := by linarith
    have h2 : s * 3 ≤ s * (3 * s + 2) := mul_le_mul_of_nonneg_left h1 hspos.le
    have h3 : s * 3 * ε₀ ≤ s * (3 * s + 2) * ε₀ := mul_le_mul_of_nonneg_right h2 hε₀.le
    change 3 * s * ε₀ ≤ s * (3 * s + 2) * ε₀
    linarith
  have hM_ge1 : ∀ k, d (u (m₀ k)) (u (n₀ k)) ≤ M := fun k ↦ (ha₁_bdd k).trans h3s_le_M
  have hM_ge2 : ∀ k, d (u (n₀ k)) (u (m₀ k + 1)) ≤ M := fun k ↦ by
    rcases hpair_props k with ⟨hmK, hgap, _, _⟩
    have hrect := hd.rect (x := u (n₀ k)) (y := u (m₀ k + 1)) (u := u (m₀ k)) (v := u (m₀ k + 2))
      (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
      (hinj.ne (by omega)) (hinj.ne (by omega))
    rw [hd.symm (u (n₀ k)) (u (m₀ k)), hd.symm (u (m₀ k + 2)) (u (m₀ k + 1))] at hrect
    have hsum : d (u (m₀ k)) (u (n₀ k)) + d (u (m₀ k)) (u (m₀ k + 2)) +
        d (u (m₀ k + 1)) (u (m₀ k + 2)) ≤ (3 * s + 2) * ε₀ := by
      linarith [hd2_lt (m₀ k) (by omega), hd1_lt (m₀ k + 1) (by omega), ha₁_bdd k]
    have hmul := mul_le_mul_of_nonneg_left hsum hspos.le
    change d (u (n₀ k)) (u (m₀ k + 1)) ≤ s * (3 * s + 2) * ε₀
    linarith
  have hM_ge3 : ∀ k, d (u (m₀ k)) (u (n₀ k + 1)) ≤ M := fun k ↦ by
    rcases hpair_props k with ⟨hmK, hgap, _, _⟩
    have hrect := hd.rect (x := u (m₀ k)) (y := u (n₀ k + 1)) (u := u (n₀ k)) (v := u (n₀ k + 2))
      (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
      (hinj.ne (by omega)) (hinj.ne (by omega))
    rw [hd.symm (u (n₀ k + 2)) (u (n₀ k + 1))] at hrect
    have hsum : d (u (m₀ k)) (u (n₀ k)) + d (u (n₀ k)) (u (n₀ k + 2)) +
        d (u (n₀ k + 1)) (u (n₀ k + 2)) ≤ (3 * s + 2) * ε₀ := by
      linarith [hd2_lt (n₀ k) (by omega), hd1_lt (n₀ k + 1) (by omega), ha₁_bdd k]
    have hmul := mul_le_mul_of_nonneg_left hsum hspos.le
    change d (u (m₀ k)) (u (n₀ k + 1)) ≤ s * (3 * s + 2) * ε₀
    linarith
  have hM_ge4 : ∀ k, d (u (m₀ k + 1)) (u (n₀ k + 1)) ≤ M := fun k ↦ by
    rcases hpair_props k with ⟨hmK, hgap, _, _⟩
    have hrect := hd.rect (x := u (m₀ k + 1)) (y := u (n₀ k + 1)) (u := u (m₀ k)) (v := u (n₀ k))
      (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
      (hinj.ne (by omega)) (hinj.ne (by omega))
    rw [hd.symm (u (m₀ k + 1)) (u (m₀ k))] at hrect
    have hsum : d (u (m₀ k)) (u (m₀ k + 1)) + d (u (m₀ k)) (u (n₀ k)) +
        d (u (n₀ k)) (u (n₀ k + 1)) ≤ (3 * s + 2) * ε₀ := by
      linarith [hd1_lt (m₀ k) (by omega), hd1_lt (n₀ k) (by omega), ha₁_bdd k]
    have hmul := mul_le_mul_of_nonneg_left hsum hspos.le
    change d (u (m₀ k + 1)) (u (n₀ k + 1)) ≤ s * (3 * s + 2) * ε₀
    linarith
  rcases isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨hd.nonneg _ _, hM_ge1 k⟩ : ∀ k, d (u (m₀ k)) (u (n₀ k)) ∈ Icc 0 M)
    with ⟨L₁, _, φ₁, hφ₁, hL₁⟩
  rcases isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨hd.nonneg _ _, hM_ge2 (φ₁ k)⟩ :
      ∀ k, d (u (n₀ (φ₁ k))) (u (m₀ (φ₁ k) + 1)) ∈ Icc 0 M)
    with ⟨L₂, _, φ₂, hφ₂, hL₂⟩
  rcases isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨hd.nonneg _ _, hM_ge3 (φ₁ (φ₂ k))⟩ :
      ∀ k, d (u (m₀ (φ₁ (φ₂ k)))) (u (n₀ (φ₁ (φ₂ k)) + 1)) ∈ Icc 0 M)
    with ⟨L₃, _, φ₃, hφ₃, hL₃⟩
  rcases isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨hd.nonneg _ _, hM_ge4 (φ₁ (φ₂ (φ₃ k)))⟩ :
      ∀ k, d (u (m₀ (φ₁ (φ₂ (φ₃ k))) + 1)) (u (n₀ (φ₁ (φ₂ (φ₃ k))) + 1)) ∈ Icc 0 M)
    with ⟨L₄, _, φ₄, hφ₄, hL₄⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  let m : ℕ → ℕ := fun k ↦ m₀ (φ k)
  let n : ℕ → ℕ := fun k ↦ n₀ (φ k)
  have hm_strict : StrictMono m := hm₀_strict.comp hφ
  have hn_strict : StrictMono n := hn₀_strict.comp hφ
  have hmn_gap : ∀ k, k < m k ∧ m k + 3 ≤ n k := fun k ↦
    ⟨lt_of_le_of_lt (hφ.id_le k) (hk_lt_m₀ (φ k)), (hpair_props (φ k)).2.1⟩
  have ht₁ : Tendsto (fun k ↦ d (u (m k)) (u (n k))) atTop (nhds L₁) :=
    hL₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have ht₂ : Tendsto (fun k ↦ d (u (n k)) (u (m k + 1))) atTop (nhds L₂) :=
    hL₂.comp (hφ₃.comp hφ₄).tendsto_atTop
  have ht₃ : Tendsto (fun k ↦ d (u (m k)) (u (n k + 1))) atTop (nhds L₃) :=
    hL₃.comp hφ₄.tendsto_atTop
  have ht₄ : Tendsto (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop (nhds L₄) := hL₄
  have hL₁_ge : ε₀ ≤ L₁ :=
    ge_of_tendsto ht₁ (Eventually.of_forall fun k ↦ (hpair_props (φ k)).2.2.1)
  have hm_top : Tendsto m atTop atTop := hm_strict.tendsto_atTop
  have hn_top : Tendsto n atTop atTop := hn_strict.tendsto_atTop
  have h_m_m1 : Tendsto (fun k ↦ d (u (m k)) (u (m k + 1))) atTop (nhds 0) := hstep1.comp hm_top
  have h_m1_m2 : Tendsto (fun k ↦ d (u (m k + 1)) (u (m k + 2))) atTop (nhds 0) :=
    hstep1.comp ((tendsto_add_atTop_nat 1).comp hm_top)
  have h_m_m2 : Tendsto (fun k ↦ d (u (m k)) (u (m k + 2))) atTop (nhds 0) := hstep2.comp hm_top
  have h_n_n1 : Tendsto (fun k ↦ d (u (n k)) (u (n k + 1))) atTop (nhds 0) := hstep1.comp hn_top
  have h_n1_n2 : Tendsto (fun k ↦ d (u (n k + 1)) (u (n k + 2))) atTop (nhds 0) :=
    hstep1.comp ((tendsto_add_atTop_nat 1).comp hn_top)
  have h_n_n2 : Tendsto (fun k ↦ d (u (n k)) (u (n k + 2))) atTop (nhds 0) := hstep2.comp hn_top
  have hlim_le : ∀ {p q r w : ℕ → ℕ} {A B₁ B₂ B₃ : ℝ},
      Tendsto (fun k ↦ d (u (p k)) (u (q k))) atTop (nhds A) →
      Tendsto (fun k ↦ d (u (p k)) (u (r k))) atTop (nhds B₁) →
      Tendsto (fun k ↦ d (u (r k)) (u (w k))) atTop (nhds B₂) →
      Tendsto (fun k ↦ d (u (w k)) (u (q k))) atTop (nhds B₃) →
      (∀ k, r k ≠ p k ∧ r k ≠ q k ∧ w k ≠ p k ∧ w k ≠ q k ∧ r k ≠ w k) →
      A ≤ s * (B₁ + B₂ + B₃) := by
    intro p q r w A B₁ B₂ B₃ hA h1 h2 h3 hne
    refine le_of_tendsto_of_tendsto hA (((h1.add h2).add h3).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    rcases hne k with ⟨h1', h2', h3', h4', h5'⟩
    exact hd.rect (hinj.ne h1') (hinj.ne h2') (hinj.ne h3') (hinj.ne h4') (hinj.ne h5')
  have h_m2_m1 : Tendsto (fun k ↦ d (u (m k + 2)) (u (m k + 1))) atTop (nhds 0) :=
    h_m1_m2.congr (fun _ ↦ hd.symm _ _)
  have h_m1_m : Tendsto (fun k ↦ d (u (m k + 1)) (u (m k))) atTop (nhds 0) :=
    h_m_m1.congr (fun _ ↦ hd.symm _ _)
  have h_n2_n : Tendsto (fun k ↦ d (u (n k + 2)) (u (n k))) atTop (nhds 0) :=
    h_n_n2.congr (fun _ ↦ hd.symm _ _)
  have h_n2_n1 : Tendsto (fun k ↦ d (u (n k + 2)) (u (n k + 1))) atTop (nhds 0) :=
    h_n1_n2.congr (fun _ ↦ hd.symm _ _)
  have h_n1_n : Tendsto (fun k ↦ d (u (n k + 1)) (u (n k))) atTop (nhds 0) :=
    h_n_n1.congr (fun _ ↦ hd.symm _ _)
  have ht₁' : Tendsto (fun k ↦ d (u (n k)) (u (m k))) atTop (nhds L₁) :=
    ht₁.congr (fun _ ↦ hd.symm _ _)
  have ht₂' : Tendsto (fun k ↦ d (u (m k + 1)) (u (n k))) atTop (nhds L₂) :=
    ht₂.congr (fun _ ↦ hd.symm _ _)
  have ht₃' : Tendsto (fun k ↦ d (u (n k + 1)) (u (m k))) atTop (nhds L₃) :=
    ht₃.congr (fun _ ↦ hd.symm _ _)
  have hL1_le_sL2 : L₁ ≤ s * L₂ := by
    simpa using hlim_le ht₁ h_m_m2 h_m2_m1 ht₂'
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL2_le_sL1 : L₂ ≤ s * L₁ := by
    simpa using hlim_le ht₂ ht₁' h_m_m2 h_m2_m1
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL1_le_sL3 : L₁ ≤ s * L₃ := by
    simpa using hlim_le ht₁ ht₃ h_n1_n2 h_n2_n
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL3_le_sL1 : L₃ ≤ s * L₁ := by
    simpa using hlim_le ht₃ ht₁ h_n_n2 h_n2_n1
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL2_le_sL3 : L₂ ≤ s * L₃ := by
    simpa using hlim_le ht₂ h_n_n1 ht₃' h_m_m1
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL3_le_sL2 : L₃ ≤ s * L₂ := by
    simpa using hlim_le ht₃ h_m_m1 ht₂' h_n_n1
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL1_le_sL4 : L₁ ≤ s * L₄ := by
    simpa using hlim_le ht₁ h_m_m1 ht₄ h_n1_n
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hL4_le_sL1 : L₄ ≤ s * L₁ := by
    simpa using hlim_le ht₄ h_m1_m ht₁ h_n_n1
      fun k ↦ by have := (hmn_gap k).2; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  let ε : ℝ := min L₁ (min L₂ L₃)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hε₀ hL₁_ge
  have hL₂_pos : 0 < L₂ := by by_contra hle; push Not at hle; nlinarith
  have hL₃_pos : 0 < L₃ := by by_contra hle; push Not at hle; nlinarith
  have hε_pos : 0 < ε := lt_min hL₁_pos (lt_min hL₂_pos hL₃_pos)
  have hε_le1 : ε ≤ L₁ := min_le_left _ _
  have hε_le2 : ε ≤ L₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le3 : ε ≤ L₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hε_cases : ε = L₁ ∨ ε = L₂ ∨ ε = L₃ := by
    rcases min_choice L₁ (min L₂ L₃) with h1 | h23
    · exact Or.inl h1
    · rcases min_choice L₂ L₃ with h2 | h3
      · exact Or.inr (Or.inl (h23.trans h2))
      · exact Or.inr (Or.inr (h23.trans h3))
  have hL₁_upper : L₁ ≤ s * ε := by rcases hε_cases with h | h | h <;> nlinarith
  have hL₂_upper : L₂ ≤ s * ε := by rcases hε_cases with h | h | h <;> nlinarith
  have hL₃_upper : L₃ ≤ s * ε := by rcases hε_cases with h | h | h <;> nlinarith
  have hL₄_lower : ε / s ≤ L₄ := (div_le_iff₀' hspos).mpr (by linarith)
  have hL₄_upper : L₄ ≤ s ^ 2 * ε := by nlinarith
  exact ⟨ε, m, n, L₁, L₂, L₃, L₄, hε_pos, hm_strict, hn_strict, hmn_gap,
    ht₁, ht₂, ht₃, ht₄, ⟨hε_le1, hL₁_upper⟩, ⟨hε_le2, hL₂_upper⟩,
    ⟨hε_le3, hL₃_upper⟩, ⟨hL₄_lower, hL₄_upper⟩⟩

/-- $\liminf$/$\limsup$ formulation of the Kari–Rossafi–Marhrani–Aamri non-Cauchy subsequence
extraction theorem for injective sequences. -/
theorem IsRectangularBMetric.exists_liminf_limsup_of_not_isCauchySeq_of_injective
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {u : ℕ → X}
    (hinj : Function.Injective u)
    (hstep1 : Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0))
    (hstep2 : Tendsto (fun n ↦ d (u n) (u (n + 2))) atTop (nhds 0))
    (hnc : ¬ IsCauchySeq d u) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, k < m k ∧ m k + 3 ≤ n k) ∧
      (ε ≤ liminf (fun k ↦ d (u (m k)) (u (n k))) atTop ∧
        liminf (fun k ↦ d (u (m k)) (u (n k))) atTop ≤
          limsup (fun k ↦ d (u (m k)) (u (n k))) atTop ∧
        limsup (fun k ↦ d (u (m k)) (u (n k))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (u (n k)) (u (m k + 1))) atTop ∧
        liminf (fun k ↦ d (u (n k)) (u (m k + 1))) atTop ≤
          limsup (fun k ↦ d (u (n k)) (u (m k + 1))) atTop ∧
        limsup (fun k ↦ d (u (n k)) (u (m k + 1))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (u (m k)) (u (n k + 1))) atTop ∧
        liminf (fun k ↦ d (u (m k)) (u (n k + 1))) atTop ≤
          limsup (fun k ↦ d (u (m k)) (u (n k + 1))) atTop ∧
        limsup (fun k ↦ d (u (m k)) (u (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop ∧
        liminf (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop ≤
          limsup (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop ∧
        limsup (fun k ↦ d (u (m k + 1)) (u (n k + 1))) atTop ≤ s ^ 2 * ε) := by
  rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
    ⟨ε, m, n, L₁, L₂, L₃, L₄, hε, hm, hn, hgap, ht₁, ht₂, ht₃, ht₄, h₁, h₂, h₃, h₄⟩
  refine ⟨ε, m, n, hε, hm, hn, hgap, ?_, ?_, ?_, ?_⟩
  · rw [ht₁.liminf_eq, ht₁.limsup_eq]; exact ⟨h₁.1, le_rfl, h₁.2⟩
  · rw [ht₂.liminf_eq, ht₂.limsup_eq]; exact ⟨h₂.1, le_rfl, h₂.2⟩
  · rw [ht₃.liminf_eq, ht₃.limsup_eq]; exact ⟨h₃.1, le_rfl, h₃.2⟩
  · rw [ht₄.liminf_eq, ht₄.limsup_eq]; exact ⟨h₄.1, le_rfl, h₄.2⟩

end NonCauchy

/-! ### Stuttering Non-Injective Counterexample on `(Bool ⊕ ℕ, nonHausdorffDist)` -/

/-- Stuttering non-injective sequence on `Bool ⊕ ℕ` setting $x_n = \mathrm{inr}(\lfloor n / 3
\rfloor)$ when $n \equiv 2 \pmod{3}$ and $x_n = \mathrm{inl}(\mathrm{false})$ otherwise, refuting
the Kari–Rossafi four-sequence lower bound when injectivity of $(x_n)$ is omitted. -/
@[expose] def stutterNonCauchySeq (n : ℕ) : Bool ⊕ ℕ :=
  if n % 3 = 2 then Sum.inr (n / 3) else Sum.inl false

/-- Definitional unfolding of `PaperLib.BRectangularMetric.stutterNonCauchySeq`. -/
lemma stutterNonCauchySeq_def (n : ℕ) :
    stutterNonCauchySeq n = if n % 3 = 2 then Sum.inr (n / 3) else Sum.inl false := rfl

/-- Pointwise evaluation formula for `PaperLib.BRectangularMetric.stutterNonCauchySeq`. -/
@[simp, grind =] lemma stutterNonCauchySeq_apply (n : ℕ) :
    stutterNonCauchySeq n = if n % 3 = 2 then Sum.inr (n / 3) else Sum.inl false := rfl

/-- For every coefficient $s \ge 1$, `PaperLib.RectangularMetric.nonHausdorffDist` on `Bool ⊕ ℕ`
is a rectangular $b$-metric with coefficient $s$. -/
theorem isRectangularBMetric_nonHausdorffDist {s : ℝ} (hs : 1 ≤ s) :
    IsRectangularBMetric s RectangularMetric.nonHausdorffDist :=
  IsRectangularBMetric.of_isRectangularMetric
    RectangularMetric.isRectangularMetric_nonHausdorffDist hs

private lemma stutterNonCauchySeq_step_bound (n r : ℕ) (hr : r = 1 ∨ r = 2) :
    RectangularMetric.nonHausdorffDist (stutterNonCauchySeq n) (stutterNonCauchySeq (n + r)) ≤
      1 / (((n / 3 : ℕ) : ℝ) + 2) := by
  have hmod : ¬ (n % 3 = 2 ∧ (n + r) % 3 = 2) := by omega
  simp only [stutterNonCauchySeq_apply]
  split_ifs with h1 h2 h2
  · exact absurd ⟨h1, h2⟩ hmod
  · simp
  · simp only [RectangularMetric.nonHausdorffDist_inl_inr]
    have hdiv : n / 3 ≤ (n + r) / 3 := Nat.div_le_div_right (by omega)
    have hpos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) + 2 := by positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hdiv 2)
  · simp only [RectangularMetric.nonHausdorffDist_self]; positivity

private lemma tendsto_inv_div_three_add_two :
    Tendsto (fun n : ℕ ↦ 1 / (((n / 3 : ℕ) : ℝ) + 2)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
  refine ⟨3 * K, fun n hn ↦ ?_⟩
  have hdiv : K ≤ n / 3 := by omega
  have hpos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) + 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hpos), div_lt_iff₀ hpos]
  have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have hcast : (K : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
  nlinarith

/-- One-step displacements along `stutterNonCauchySeq` converge to $0$. -/
theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_succ :
    Tendsto (fun n ↦ RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 1))) atTop (nhds 0) :=
  squeeze_zero
    (fun _ ↦ RectangularMetric.isRectangularMetric_nonHausdorffDist.nonneg _ _)
    (fun n ↦ stutterNonCauchySeq_step_bound n 1 (Or.inl rfl))
    tendsto_inv_div_three_add_two

/-- Two-step displacements along `stutterNonCauchySeq` converge to $0$. -/
theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two :
    Tendsto (fun n ↦ RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 2))) atTop (nhds 0) :=
  squeeze_zero
    (fun _ ↦ RectangularMetric.isRectangularMetric_nonHausdorffDist.nonneg _ _)
    (fun n ↦ stutterNonCauchySeq_step_bound n 2 (Or.inr rfl))
    tendsto_inv_div_three_add_two

/-- `stutterNonCauchySeq` is not Cauchy in
`(Bool ⊕ ℕ, PaperLib.RectangularMetric.nonHausdorffDist)`. -/
theorem not_isCauchySeq_stutterNonCauchySeq :
    ¬ IsCauchySeq RectangularMetric.nonHausdorffDist stutterNonCauchySeq := by
  intro hc
  rcases hc (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hlt := hN (3 * N + 2) (by omega) (3 * N + 5) (by omega)
  have hm1 : (3 * N + 2) % 3 = 2 := by omega
  have hm2 : (3 * N + 5) % 3 = 2 := by omega
  have hne : (3 * N + 2) / 3 ≠ (3 * N + 5) / 3 := by omega
  simp only [stutterNonCauchySeq_apply, hm1, hm2, ↓reduceIte,
    RectangularMetric.nonHausdorffDist_inr_inr, hne] at hlt
  norm_num at hlt

private lemma stutterNonCauchySeq_eq_inl_or_succ_eq_inl (i : ℕ) :
    stutterNonCauchySeq i = Sum.inl false ∨ stutterNonCauchySeq (i + 1) = Sum.inl false := by
  by_cases h : i % 3 = 2
  · right; have h1 : (i + 1) % 3 ≠ 2 := by omega
    simp [stutterNonCauchySeq_apply, h1]
  · left; simp [stutterNonCauchySeq_apply, h]

private lemma liminf_le_zero_of_frequently_zero {w : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ w k)
    (hfreq : ∃ᶠ k in atTop, w k = 0) : liminf w atTop ≤ 0 :=
  liminf_le_of_frequently_le (hfreq.mono fun _ hk ↦ hk.le)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hnonneg))

/-- **Necessity of injectivity in Kari–Rossafi subsequence extraction**: for every $s \ge 1$,
every $\varepsilon > 0$, and *every* pair of index maps $m, n : \mathbb{N} \to \mathbb{N}$, the
four Kari–Rossafi $\liminf$ lower bounds cannot hold simultaneously along `stutterNonCauchySeq`. -/
theorem not_all_liminf_ge_stutterNonCauchySeq {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε)
    (m n : ℕ → ℕ) :
    ¬ (ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k)) (stutterNonCauchySeq (n k))) atTop ∧
        ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (n k)) (stutterNonCauchySeq (m k + 1))) atTop ∧
        ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k)) (stutterNonCauchySeq (n k + 1))) atTop ∧
        ε / s ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k + 1)) (stutterNonCauchySeq (n k + 1))) atTop) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hnonneg : ∀ p q, 0 ≤ RectangularMetric.nonHausdorffDist p q :=
    RectangularMetric.isRectangularMetric_nonHausdorffDist.nonneg
  have hzero_each : ∀ k,
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k))
        (stutterNonCauchySeq (n k)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (n k))
        (stutterNonCauchySeq (m k + 1)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k))
        (stutterNonCauchySeq (n k + 1)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k + 1))
        (stutterNonCauchySeq (n k + 1)) = 0 := fun k ↦ by
    rcases stutterNonCauchySeq_eq_inl_or_succ_eq_inl (m k) with hm0 | hm1 <;>
      rcases stutterNonCauchySeq_eq_inl_or_succ_eq_inl (n k) with hn0 | hn1
    · exact Or.inl (by rw [hm0, hn0, RectangularMetric.nonHausdorffDist_self])
    · exact Or.inr (Or.inr (Or.inl (by rw [hm0, hn1, RectangularMetric.nonHausdorffDist_self])))
    · exact Or.inr (Or.inl (by rw [hm1, hn0, RectangularMetric.nonHausdorffDist_self]))
    · exact Or.inr (Or.inr (Or.inr (by rw [hm1, hn1, RectangularMetric.nonHausdorffDist_self])))
  have hfreq_all : ∃ᶠ k in atTop,
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k))
        (stutterNonCauchySeq (n k)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (n k))
        (stutterNonCauchySeq (m k + 1)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k))
        (stutterNonCauchySeq (n k + 1)) = 0 ∨
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq (m k + 1))
        (stutterNonCauchySeq (n k + 1)) = 0 :=
    (Eventually.of_forall (f := atTop) hzero_each).frequently
  rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at hfreq_all
  have hεs : 0 < ε / s := div_pos hε (zero_lt_one.trans_le hs)
  rcases hfreq_all with hf1 | hf2 | hf3 | hf4
  · linarith [liminf_le_zero_of_frequently_zero (fun _ ↦ hnonneg _ _) hf1]
  · linarith [liminf_le_zero_of_frequently_zero (fun _ ↦ hnonneg _ _) hf2]
  · linarith [liminf_le_zero_of_frequently_zero (fun _ ↦ hnonneg _ _) hf3]
  · linarith [liminf_le_zero_of_frequently_zero (fun _ ↦ hnonneg _ _) hf4]

end PaperLib.BRectangularMetric
