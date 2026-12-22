/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Upper Semi-Inner Brackets, Accretive Relations, and $m$-Accretive Operators

This module develops the foundational Banach-space theory of directional semi-inner brackets and
nonlinear accretive and $m$-accretive multivalued operators on any real normed space `E`.

Given `z k : E`, convexity of the norm implies that the directional difference quotient
`t ↦ (‖k + t • z‖ - ‖k‖) / t` is monotone nondecreasing on `(0, ∞)` and bounded in `[-‖z‖, ‖z‖]`.
Its infimum over `t > 0` defines the upper semi-inner bracket `AccretiveOperator.upperSemiInner z k`
(`⟨z, k⟩₊`), which agrees with the right-hand directional derivative as `t → 0⁺`, while
`AccretiveOperator.lowerSemiInner z k` (`⟨z, k⟩₋ := -⟨-z, k⟩₊`) agrees with the supremum and
left-hand limit over `t < 0`.

On top of the full directional-bracket calculus (subadditivity, first-slot $1$-Lipschitz
continuity, positive homogeneity, second-slot positive scaling invariance, sign symmetry, radial
shift identity, joint upper semicontinuity, sequential nonnegativity closure, and real
inner-product specialization), we formulate multivalued operators `A : E → Set E`, single-valued
partial operators `ofPartFun D L`, accretivity (`IsAccretive`), Kato's semi-inner characterization,
graphical approximation closure (`isAccretive_of_approx`), subset-invariant range conditions
(`HasRangeConditionOn`), $m$-accretivity (`IsMAccretive`), $1$-Lipschitz resolvent contractions,
Kobayashi's two-step resolvent inequalities in both bracket and norm forms, closedness of the graph
of an $m$-accretive operator, and concrete positive and negative witnesses on `ℝ`.

## Main declarations

* `AccretiveOperator.upperSemiInner`, `AccretiveOperator.lowerSemiInner`: upper and lower
  directional semi-inner brackets on a real normed space `E`.
* `AccretiveOperator.norm_sub_div_monotoneOn`,
  `AccretiveOperator.tendsto_norm_sub_div_upperSemiInner`,
  `AccretiveOperator.upperSemiInner_add_smul_self`,
  `AccretiveOperator.upperSemicontinuous_upperSemiInner`,
  `AccretiveOperator.nonneg_upperSemiInner_of_tendsto`,
  `AccretiveOperator.upperSemiInner_eq_inner_div_norm`: monotonicity, right-hand limit, calculus,
  semicontinuity, and Hilbert-space specialization of semi-inner brackets.
* `AccretiveOperator.graph`, `AccretiveOperator.dom`, `AccretiveOperator.ofPartFun`,
  `AccretiveOperator.ofFun`: graph, effective domain, and partial/global single-valued operator
  embeddings.
* `AccretiveOperator.IsAccretive`, `AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg`,
  `AccretiveOperator.isAccretive_iff_inner_nonneg`, `AccretiveOperator.isAccretive_of_approx`:
  accretivity, Kato's characterization, Hilbert monotonicity equivalence, and graphical limit
  closure.
* `AccretiveOperator.resolventRange`, `AccretiveOperator.HasRangeConditionOn`,
  `AccretiveOperator.IsMAccretive`, `AccretiveOperator.IsAccretive.kobayashi_step_upperSemiInner`,
  `AccretiveOperator.IsAccretive.kobayashi_step`, `AccretiveOperator.IsMAccretive.resolvent`,
  `AccretiveOperator.IsMAccretive.lipschitzWith_one_resolvent`,
  `AccretiveOperator.IsMAccretive.isClosed_graph`: range conditions, Kobayashi's two-parameter
  resolvent estimate, canonical $1$-Lipschitz resolvent, and graph closedness.
* `AccretiveOperator.isMAccretive_cubicReal`, `AccretiveOperator.isMAccretive_realSignum`,
  `AccretiveOperator.not_isAccretive_negReal`: nontrivial single-valued, multivalued, and negative
  witnesses on `ℝ`.

## References

* Viorel Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer
  Monographs in Mathematics, 2010.
* Philippe Bénilan, *Équations d'évolution dans un espace de Banach quelconque et applications*,
  Ph.D. thesis, Université de Paris-Sud, Orsay, 1972.
* Michael G. Crandall and Thomas M. Liggett, *Generation of semi-groups of nonlinear
  transformations on general Banach spaces*, Amer. J. Math. 93 (1971), 265–298.
* Lawrence C. Evans, *Nonlinear evolution equations in an arbitrary Banach space*, Israel J. Math.
  26 (1977), 1–42.
* Tosio Kato, *Nonlinear semigroups and evolution equations*, J. Math. Soc. Japan 19 (1967),
  508–520.
* Yoshikazu Kobayashi, *Difference approximation of Cauchy problems for quasi-dissipative operators
  and generation of nonlinear semigroups*, J. Math. Soc. Japan 27 (1975), 640–665.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Pointwise Topology

namespace AccretiveOperator

/-! ### Upper and lower semi-inner brackets -/

section SemiInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of the norm makes the directional difference quotient
`t ↦ (‖k + t • z‖ - ‖k‖) / t` monotone nondecreasing on `(0, ∞)`. -/
theorem norm_sub_div_monotoneOn (z k : E) :
    MonotoneOn (fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hcomb : k + s • z = (1 - s / t) • k + (s / t) • (k + t • z) := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
    abel
  have h1 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
  have h2 : 0 ≤ s / t := div_nonneg hs_pos.le ht_pos.le
  have htri : ‖k + s • z‖ ≤ (1 - s / t) * ‖k‖ + (s / t) * ‖k + t • z‖ := by
    calc
      ‖k + s • z‖ = ‖(1 - s / t) • k + (s / t) • (k + t • z)‖ := by rw [← hcomb]
      _ ≤ ‖(1 - s / t) • k‖ + ‖(s / t) • (k + t • z)‖ := norm_add_le _ _
      _ = (1 - s / t) * ‖k‖ + (s / t) * ‖k + t • z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hmul : t * ‖k + s • z‖ ≤ (t - s) * ‖k‖ + s * ‖k + t • z‖ := by
    have hm := mul_le_mul_of_nonneg_left htri ht_pos.le
    have h1' : t * (1 - s / t) = t - s := by field_simp [ht_pos.ne']
    have h2' : t * (s / t) = s := mul_div_cancel₀ s ht_pos.ne'
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1', h2'] at hm
    exact hm
  rw [div_le_div_iff₀ hs_pos ht_pos]
  nlinarith

/-- Pointwise monotonicity of `(‖k + t • z‖ - ‖k‖) / t` for `0 < s` and `s ≤ t`. -/
theorem norm_sub_div_le_norm_sub_div {z k : E} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (‖k + s • z‖ - ‖k‖) / s ≤ (‖k + t • z‖ - ‖k‖) / t :=
  norm_sub_div_monotoneOn z k hs (hs.trans_le hst) hst

/-- For `0 < t`, the difference quotient `(‖k + t • z‖ - ‖k‖) / t` is bounded below by `-‖z‖`. -/
theorem neg_norm_le_norm_sub_div {z k : E} {t : ℝ} (ht : 0 < t) :
    -‖z‖ ≤ (‖k + t • z‖ - ‖k‖) / t := by
  rw [le_div_iff₀ ht]
  have htri : ‖k‖ - ‖k + t • z‖ ≤ ‖t • z‖ := by
    simpa [sub_add_cancel_left, norm_neg] using norm_sub_norm_le k (k + t • z)
  rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
  linarith

/-- For `0 < t`, the difference quotient `(‖k + t • z‖ - ‖k‖) / t` is bounded above by `‖z‖`. -/
theorem norm_sub_div_le_norm {z k : E} {t : ℝ} (ht : 0 < t) :
    (‖k + t • z‖ - ‖k‖) / t ≤ ‖z‖ := by
  rw [div_le_iff₀ ht]
  have htri : ‖k + t • z‖ ≤ ‖k‖ + ‖t • z‖ := norm_add_le k (t • z)
  rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
  linarith

/-- For `0 < t`, `|(‖k + t • z‖ - ‖k‖) / t| ≤ ‖z‖`. -/
theorem abs_norm_sub_div_le_norm {z k : E} {t : ℝ} (ht : 0 < t) :
    |(‖k + t • z‖ - ‖k‖) / t| ≤ ‖z‖ :=
  abs_le.mpr ⟨neg_norm_le_norm_sub_div ht, norm_sub_div_le_norm ht⟩

private lemma bddBelow_image_norm_sub_div (z k : E) :
    BddBelow ((fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) '' Set.Ioi 0) := by
  refine ⟨-‖z‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact neg_norm_le_norm_sub_div ht

/-- The **upper semi-inner bracket** `⟨z, k⟩₊ := inf_{t > 0} (‖k + t • z‖ - ‖k‖) / t` of `z` with
respect to `k` on a real normed space `E`. -/
noncomputable def upperSemiInner (z k : E) : ℝ :=
  sInf ((fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) '' Set.Ioi 0)

/-- Defining infimum formula for `upperSemiInner`. -/
theorem upperSemiInner_def (z k : E) :
    upperSemiInner z k = sInf ((fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) '' Set.Ioi 0) :=
  rfl

/-- The **lower semi-inner bracket** `⟨z, k⟩₋ := -⟨-z, k⟩₊` of `z` with respect to `k` on a real
normed space `E`. -/
noncomputable def lowerSemiInner (z k : E) : ℝ :=
  -upperSemiInner (-z) k

/-- Defining formula for `lowerSemiInner`. -/
theorem lowerSemiInner_def (z k : E) :
    lowerSemiInner z k = -upperSemiInner (-z) k :=
  rfl

/-- `lowerSemiInner z k` equals the supremum of `(‖k + t • z‖ - ‖k‖) / t` over `t < 0`. -/
theorem lowerSemiInner_eq_sSup_Iio (z k : E) :
    lowerSemiInner z k = sSup ((fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) '' Set.Iio 0) := by
  have hset :
      ((fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t) '' Set.Iio 0) =
        -((fun s : ℝ ↦ (‖k + s • (-z)‖ - ‖k‖) / s) '' Set.Ioi 0) := by
    ext r
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_neg, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨-t, neg_pos.mpr ht, ?_⟩
      rw [neg_smul, smul_neg, neg_neg]
      ring
    · rintro ⟨s, hs, hr⟩
      refine ⟨-s, neg_lt_zero.mpr hs, ?_⟩
      have hneg : (‖k + (-s) • z‖ - ‖k‖) / (-s) = -((‖k + s • (-z)‖ - ‖k‖) / s) := by
        rw [neg_smul, smul_neg]
        ring
      rw [hneg, hr, neg_neg]
  rw [lowerSemiInner_def, upperSemiInner_def, hset, Real.sSup_neg]

/-- Every positive step size bounds `upperSemiInner z k` from above. -/
theorem upperSemiInner_le_div {z k : E} {t : ℝ} (ht : 0 < t) :
    upperSemiInner z k ≤ (‖k + t • z‖ - ‖k‖) / t :=
  csInf_le (bddBelow_image_norm_sub_div z k) ⟨t, ht, rfl⟩

/-- Greatest-lower-bound characterization of `c ≤ upperSemiInner z k`. -/
theorem le_upperSemiInner_iff {z k : E} {c : ℝ} :
    c ≤ upperSemiInner z k ↔ ∀ t > 0, c ≤ (‖k + t • z‖ - ‖k‖) / t := by
  rw [upperSemiInner_def,
    le_csInf_iff (bddBelow_image_norm_sub_div z k) (Set.Nonempty.image _ ⟨1, zero_lt_one⟩)]
  constructor
  · intro h t ht
    exact h _ ⟨t, ht, rfl⟩
  · rintro h _ ⟨t, ht, rfl⟩
    exact h t ht

/-- Every negative step size bounds `lowerSemiInner z k` from below. -/
theorem div_le_lowerSemiInner {z k : E} {t : ℝ} (ht : t < 0) :
    (‖k + t • z‖ - ‖k‖) / t ≤ lowerSemiInner z k := by
  rw [lowerSemiInner_def, le_neg]
  have h := upperSemiInner_le_div (z := -z) (k := k) (neg_pos.mpr ht)
  have heq : (‖k + (-t) • (-z)‖ - ‖k‖) / (-t) = -((‖k + t • z‖ - ‖k‖) / t) := by
    rw [neg_smul, smul_neg, neg_neg]
    ring
  linarith

/-- Right-hand directional limit `(‖k + t • z‖ - ‖k‖) / t → upperSemiInner z k` as `t → 0⁺`. -/
theorem tendsto_norm_sub_div_upperSemiInner (z k : E) :
    Filter.Tendsto (fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (upperSemiInner z k)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb.trans_le (upperSemiInner_le_div ht)
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (bddBelow_image_norm_sub_div z k)
        (Set.Nonempty.image _ ⟨1, zero_lt_one⟩)).mp hb
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (norm_sub_div_monotoneOn z k ht.1 ht₀ ht.2.le).trans_lt hlt

/-- Uniqueness of the right-hand limit identifying `upperSemiInner z k`. -/
theorem upperSemiInner_eq_of_tendsto {z k : E} {L : ℝ}
    (h : Filter.Tendsto (fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    upperSemiInner z k = L :=
  tendsto_nhds_unique (tendsto_norm_sub_div_upperSemiInner z k) h

/-- Left-hand directional limit `(‖k + t • z‖ - ‖k‖) / t → lowerSemiInner z k` as `t → 0⁻`. -/
theorem tendsto_norm_sub_div_lowerSemiInner (z k : E) :
    Filter.Tendsto (fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t)
      (nhdsWithin 0 (Set.Iio 0)) (nhds (lowerSemiInner z k)) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using continuous_neg.tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ neg_pos.mpr ht⟩
  rw [lowerSemiInner_def]
  refine (((tendsto_norm_sub_div_upperSemiInner (-z) k).comp hneg).neg).congr fun t ↦ ?_
  dsimp
  rw [neg_smul, smul_neg, neg_neg]
  ring

/-- The upper semi-inner bracket vanishes when its first argument is zero. -/
@[simp, grind =]
theorem upperSemiInner_zero_left (k : E) : upperSemiInner 0 k = 0 := by
  refine upperSemiInner_eq_of_tendsto ?_
  exact tendsto_const_nhds.congr fun t ↦ by simp

/-- At base point `0`, `upperSemiInner z 0` equals `‖z‖`. -/
@[simp, grind =]
theorem upperSemiInner_zero_right (z : E) : upperSemiInner z 0 = ‖z‖ := by
  refine upperSemiInner_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_cancel_left₀ _ ht.ne']

/-- Diagonal evaluation `⟨k, k⟩₊ = ‖k‖`. -/
@[simp, grind =]
theorem upperSemiInner_self (k : E) : upperSemiInner k k = ‖k‖ := by
  refine upperSemiInner_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hcomb : k + t • k = (1 + t) • k := by rw [add_smul, one_smul]
  rw [hcomb, norm_smul, Real.norm_of_nonneg (by linarith)]
  field_simp [ht.ne']
  ring

/-- Anti-diagonal evaluation `⟨-k, k⟩₊ = -‖k‖`. -/
@[simp, grind =]
theorem upperSemiInner_neg_self (k : E) : upperSemiInner (-k) k = -‖k‖ := by
  refine upperSemiInner_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hcomb : k + t • (-k) = (1 - t) • k := by
    rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]
  rw [hcomb, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
  field_simp [ht.1.ne']
  ring

/-- The lower semi-inner bracket vanishes when its first argument is zero. -/
@[simp, grind =]
theorem lowerSemiInner_zero_left (k : E) : lowerSemiInner 0 k = 0 := by
  simp [lowerSemiInner_def]

/-- At base point `0`, `lowerSemiInner z 0` equals `-‖z‖`. -/
@[simp, grind =]
theorem lowerSemiInner_zero_right (z : E) : lowerSemiInner z 0 = -‖z‖ := by
  simp [lowerSemiInner_def]

/-- Diagonal evaluation `⟨k, k⟩₋ = ‖k‖`. -/
@[simp, grind =]
theorem lowerSemiInner_self (k : E) : lowerSemiInner k k = ‖k‖ := by
  simp [lowerSemiInner_def]

/-- `upperSemiInner z k` is bounded above by `‖z‖`. -/
theorem upperSemiInner_le_norm (z k : E) : upperSemiInner z k ≤ ‖z‖ :=
  (upperSemiInner_le_div zero_lt_one).trans (norm_sub_div_le_norm zero_lt_one)

/-- `upperSemiInner z k` is bounded below by `-‖z‖`. -/
theorem neg_norm_le_upperSemiInner (z k : E) : -‖z‖ ≤ upperSemiInner z k :=
  le_upperSemiInner_iff.mpr fun _ ht ↦ neg_norm_le_norm_sub_div ht

/-- Norm bound `|⟨z, k⟩₊| ≤ ‖z‖`. -/
theorem abs_upperSemiInner_le (z k : E) : |upperSemiInner z k| ≤ ‖z‖ :=
  abs_le.mpr ⟨neg_norm_le_upperSemiInner z k, upperSemiInner_le_norm z k⟩

/-- Norm bound `|⟨z, k⟩₋| ≤ ‖z‖`. -/
theorem abs_lowerSemiInner_le (z k : E) : |lowerSemiInner z k| ≤ ‖z‖ := by
  rw [lowerSemiInner_def, abs_neg]
  simpa using abs_upperSemiInner_le (-z) k

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa using (continuous_const_mul c).tendsto (0 : ℝ) :
        Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc ht⟩

/-- Subadditivity of `upperSemiInner` in its first argument. -/
theorem upperSemiInner_add_le (z₁ z₂ k : E) :
    upperSemiInner (z₁ + z₂) k ≤ upperSemiInner z₁ k + upperSemiInner z₂ k := by
  have hmul := tendsto_const_mul_nhdsGT_zero zero_lt_two
  have h1 := (tendsto_norm_sub_div_upperSemiInner z₁ k).comp hmul
  have h2 := (tendsto_norm_sub_div_upperSemiInner z₂ k).comp hmul
  refine le_of_tendsto_of_tendsto (tendsto_norm_sub_div_upperSemiInner (z₁ + z₂) k) (h1.add h2) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp
  have hcomb : (2 : ℝ) • (k + t • (z₁ + z₂)) = (k + (2 * t) • z₁) + (k + (2 * t) • z₂) := by
    rw [two_smul, smul_add, mul_smul, mul_smul, two_smul, two_smul]
    abel
  have htri : 2 * ‖k + t • (z₁ + z₂)‖ ≤ ‖k + (2 * t) • z₁‖ + ‖k + (2 * t) • z₂‖ := by
    calc
      2 * ‖k + t • (z₁ + z₂)‖ = ‖(2 : ℝ) • (k + t • (z₁ + z₂))‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖(k + (2 * t) • z₁) + (k + (2 * t) • z₂)‖ := by rw [hcomb]
      _ ≤ ‖k + (2 * t) • z₁‖ + ‖k + (2 * t) • z₂‖ := norm_add_le _ _
  have hsum :
      (‖k + (2 * t) • z₁‖ - ‖k‖) / (2 * t) + (‖k + (2 * t) • z₂‖ - ‖k‖) / (2 * t) =
        (‖k + (2 * t) • z₁‖ + ‖k + (2 * t) • z₂‖ - 2 * ‖k‖) / (2 * t) := by
    field_simp [ht.ne']
    ring
  rw [hsum, div_le_div_iff₀ ht (by positivity)]
  nlinarith

/-- Positive homogeneity of `upperSemiInner` in its first argument (`0 ≤ c`). -/
theorem upperSemiInner_smul_left {z k : E} {c : ℝ} (hc : 0 ≤ c) :
    upperSemiInner (c • z) k = c * upperSemiInner z k := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine upperSemiInner_eq_of_tendsto ?_
    refine (((tendsto_norm_sub_div_upperSemiInner z k).comp
      (tendsto_const_mul_nhdsGT_zero hc_pos)).const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp
    rw [smul_smul, mul_comm t c]
    field_simp [hc_pos.ne', ht.ne']

/-- Invariance of `upperSemiInner` under positive scaling of its second argument (`0 < c`). -/
theorem upperSemiInner_smul_right_of_pos {z k : E} {c : ℝ} (hc : 0 < c) :
    upperSemiInner z (c • k) = upperSemiInner z k := by
  refine upperSemiInner_eq_of_tendsto ?_
  refine ((tendsto_norm_sub_div_upperSemiInner z k).comp
    (tendsto_const_mul_nhdsGT_zero (inv_pos.mpr hc))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp
  have hsm : c • k + t • z = c • (k + (c⁻¹ * t) • z) := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hsm, norm_smul, norm_smul, Real.norm_of_nonneg hc.le]
  field_simp [hc.ne', ht.ne']

/-- Simultaneous sign symmetry `⟨-z, -k⟩₊ = ⟨z, k⟩₊`. -/
@[simp, grind =]
theorem upperSemiInner_neg_neg (z k : E) :
    upperSemiInner (-z) (-k) = upperSemiInner z k := by
  rw [upperSemiInner_def, upperSemiInner_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hnorm : ‖-k + t • (-z)‖ = ‖k + t • z‖ := by
    rw [smul_neg, ← neg_add, norm_neg]
  rw [hnorm, norm_neg]

/-- **Radial shift identity**: `⟨z + α • k, k⟩₊ = ⟨z, k⟩₊ + α * ‖k‖` for every `α : ℝ`. -/
theorem upperSemiInner_add_smul_self (α : ℝ) (z k : E) :
    upperSemiInner (z + α • k) k = upperSemiInner z k + α * ‖k‖ := by
  let s : ℝ → ℝ := fun t ↦ t / (1 + t * α)
  have hden_cont : Continuous (fun t : ℝ ↦ 1 + t * α) := by fun_prop
  have hden_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t * α :=
    hden_cont.tendsto 0 |>.eventually (Ioi_mem_nhds (by norm_num))
  have hs_nhds : Tendsto s (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt s 0 :=
      ContinuousAt.div continuousAt_id hden_cont.continuousAt (by norm_num)
    simpa [s] using hc.tendsto
  have hs_gt : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs_nhds.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hden_pos] with t (ht : 0 < t) hden
    exact div_pos ht hden
  refine upperSemiInner_eq_of_tendsto ?_
  refine (((tendsto_norm_sub_div_upperSemiInner z k).comp hs_gt).add_const (α * ‖k‖)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hden_pos] with t (ht : 0 < t) hden
  dsimp [s]
  have hts : (1 + t * α) * (t / (1 + t * α)) = t := mul_div_cancel₀ t hden.ne'
  have hcomb : k + t • (z + α • k) = (1 + t * α) • (k + (t / (1 + t * α)) • z) := by
    rw [smul_add (1 + t * α), smul_smul, hts, add_smul, one_smul, smul_add, mul_smul]
    abel
  rw [hcomb, norm_smul, Real.norm_of_nonneg hden.le]
  field_simp [ht.ne', hden.ne']
  ring

/-- Unit radial subtraction identity `⟨z - k, k⟩₊ = ⟨z, k⟩₊ - ‖k‖`. -/
theorem upperSemiInner_sub_self (z k : E) :
    upperSemiInner (z - k) k = upperSemiInner z k - ‖k‖ := by
  have h : z - k = z + (-1 : ℝ) • k := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, upperSemiInner_add_smul_self, neg_one_mul, sub_eq_add_neg]

/-- The lower semi-inner bracket never exceeds the upper semi-inner bracket. -/
theorem lowerSemiInner_le_upperSemiInner (z k : E) :
    lowerSemiInner z k ≤ upperSemiInner z k := by
  have h := upperSemiInner_add_le z (-z) k
  rw [add_neg_cancel, upperSemiInner_zero_left] at h
  rw [lowerSemiInner_def]
  linarith

/-- First-slot $1$-Lipschitz estimate `|⟨z₁, k⟩₊ - ⟨z₂, k⟩₊| ≤ ‖z₁ - z₂‖`. -/
theorem abs_upperSemiInner_sub_le (z₁ z₂ k : E) :
    |upperSemiInner z₁ k - upperSemiInner z₂ k| ≤ ‖z₁ - z₂‖ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := upperSemiInner_add_le (z₁ - z₂) z₂ k
    rw [sub_add_cancel] at h
    linarith [upperSemiInner_le_norm (z₁ - z₂) k]
  · have h := upperSemiInner_add_le (z₂ - z₁) z₁ k
    rw [sub_add_cancel] at h
    have hnorm : ‖z₂ - z₁‖ = ‖z₁ - z₂‖ := norm_sub_rev z₂ z₁
    linarith [upperSemiInner_le_norm (z₂ - z₁) k]

/-- For each fixed `k : E`, `z ↦ upperSemiInner z k` is $1$-Lipschitz. -/
theorem lipschitzWith_one_upperSemiInner_left (k : E) :
    LipschitzWith 1 (fun z : E ↦ upperSemiInner z k) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using abs_upperSemiInner_sub_le z₁ z₂ k

/-- For each fixed `k : E`, `z ↦ upperSemiInner z k` is continuous. -/
theorem continuous_upperSemiInner_left (k : E) :
    Continuous (fun z : E ↦ upperSemiInner z k) :=
  (lipschitzWith_one_upperSemiInner_left k).continuous

/-- Joint upper semicontinuity of `(z, k) ↦ upperSemiInner z k` on `E × E`. -/
theorem upperSemicontinuous_upperSemiInner :
    UpperSemicontinuous (fun p : E × E ↦ upperSemiInner p.1 p.2) := by
  intro p b hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_image_norm_sub_div p.1 p.2)
      (Set.Nonempty.image _ ⟨1, zero_lt_one⟩)).mp hb
  have hcont : Continuous (fun q : E × E ↦ (‖q.2 + t • q.1‖ - ‖q.2‖) / t) := by fun_prop
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with q hq
  exact (upperSemiInner_le_div ht).trans_lt hq

/-- Filter/sequential closure of nonnegativity of `upperSemiInner`: if `u i → z`, `v i → k` along a
nonempty filter `l`, and `0 ≤ upperSemiInner (u i) (v i)` for all `i`, then
`0 ≤ upperSemiInner z k`. -/
theorem nonneg_upperSemiInner_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → E} {z k : E} (hu : Filter.Tendsto u l (nhds z)) (hv : Filter.Tendsto v l (nhds k))
    (h_nonneg : ∀ i, 0 ≤ upperSemiInner (u i) (v i)) :
    0 ≤ upperSemiInner z k := by
  refine le_upperSemiInner_iff.mpr fun t ht ↦ ?_
  have hlim :
      Tendsto (fun i ↦ (‖v i + t • u i‖ - ‖v i‖) / t) l (𝓝 ((‖k + t • z‖ - ‖k‖) / t)) :=
    (((hv.add (hu.const_smul t)).norm.sub hv.norm).div_const t)
  exact ge_of_tendsto' hlim fun i ↦ (h_nonneg i).trans (upperSemiInner_le_div ht)

end SemiInner

/-! ### Specialization to real inner-product spaces -/

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner-product space `H`, `⟨z, k⟩₊ = ⟪z, k⟫_ℝ / ‖k‖` whenever `k ≠ 0`. -/
theorem upperSemiInner_eq_inner_div_norm {z k : H} (hk : k ≠ 0) :
    upperSemiInner z k = ⟪z, k⟫_ℝ / ‖k‖ := by
  have hknorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  refine upperSemiInner_eq_of_tendsto ?_
  have hnum : Tendsto (fun t : ℝ ↦ 2 * ⟪z, k⟫_ℝ + t * ‖z‖ ^ 2) (𝓝 0) (𝓝 (2 * ⟪z, k⟫_ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * ⟪z, k⟫_ℝ + t * ‖z‖ ^ 2) := by fun_prop
    simpa using hc.tendsto 0
  have hden : Tendsto (fun t : ℝ ↦ ‖k + t • z‖ + ‖k‖) (𝓝 0) (𝓝 (‖k‖ + ‖k‖)) := by
    have hc : Continuous (fun t : ℝ ↦ ‖k + t • z‖ + ‖k‖) := by fun_prop
    simpa using hc.tendsto 0
  have hquot :
      Tendsto (fun t : ℝ ↦ (2 * ⟪z, k⟫_ℝ + t * ‖z‖ ^ 2) / (‖k + t • z‖ + ‖k‖))
        (𝓝 0) (𝓝 (⟪z, k⟫_ℝ / ‖k‖)) := by
    have h2k : ‖k‖ + ‖k‖ ≠ 0 := by linarith
    have hdiv := hnum.div hden h2k
    have hval : (2 * ⟪z, k⟫_ℝ) / (‖k‖ + ‖k‖) = ⟪z, k⟫_ℝ / ‖k‖ := by
      have hsum : ‖k‖ + ‖k‖ = 2 * ‖k‖ := by ring
      rw [hsum, mul_div_mul_left _ _ two_ne_zero]
    rwa [hval] at hdiv
  refine (hquot.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hpos : 0 < ‖k + t • z‖ + ‖k‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hknorm
  have hsq :
      (‖k + t • z‖ - ‖k‖) * (‖k + t • z‖ + ‖k‖) = t * (2 * ⟪z, k⟫_ℝ + t * ‖z‖ ^ 2) := by
    calc
      (‖k + t • z‖ - ‖k‖) * (‖k + t • z‖ + ‖k‖) = ‖k + t • z‖ ^ 2 - ‖k‖ ^ 2 := by ring
      _ = (‖k‖ ^ 2 + 2 * ⟪k, t • z⟫_ℝ + ‖t • z‖ ^ 2) - ‖k‖ ^ 2 := by rw [norm_add_sq_real]
      _ = t * (2 * ⟪z, k⟫_ℝ + t * ‖z‖ ^ 2) := by
        rw [real_inner_smul_right, real_inner_comm z k, norm_smul, Real.norm_of_nonneg ht.le]
        ring
  rw [div_eq_div_iff hpos.ne' ht.ne']
  linarith

/-- In a real inner-product space `H`, `⟨z, k⟩₋ = ⟪z, k⟫_ℝ / ‖k‖` whenever `k ≠ 0`. -/
theorem lowerSemiInner_eq_inner_div_norm {z k : H} (hk : k ≠ 0) :
    lowerSemiInner z k = ⟪z, k⟫_ℝ / ‖k‖ := by
  rw [lowerSemiInner_def, upperSemiInner_eq_inner_div_norm hk, inner_neg_left, neg_div, neg_neg]

/-- In any real inner-product space `H`, `0 ≤ upperSemiInner z k ↔ 0 ≤ ⟪z, k⟫_ℝ` unconditionally
(including `k = 0`). -/
theorem upperSemiInner_nonneg_iff_inner_nonneg {z k : H} :
    0 ≤ upperSemiInner z k ↔ 0 ≤ ⟪z, k⟫_ℝ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [norm_nonneg]
  · rw [upperSemiInner_eq_inner_div_norm hk]
    have hknorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
    exact ⟨fun h ↦ by simpa [div_mul_cancel₀ _ hknorm.ne'] using mul_nonneg h hknorm.le,
      fun h ↦ div_nonneg h hknorm.le⟩

end InnerProduct

/-! ### Multivalued and partial single-valued operators -/

section Operators

variable {E : Type*}

/-- The **graph** `{(x, u) | u ∈ A x}` of a multivalued operator `A : E → Set E`. -/
def graph (A : E → Set E) : Set (E × E) :=
  {p | p.2 ∈ A p.1}

/-- Defining formula for `graph`. -/
theorem graph_def (A : E → Set E) : graph A = {p | p.2 ∈ A p.1} :=
  rfl

/-- Membership in `graph A`. -/
@[simp, grind =]
theorem mem_graph_iff {A : E → Set E} {p : E × E} : p ∈ graph A ↔ p.2 ∈ A p.1 := Iff.rfl

/-- The **effective domain** `D(A) := {x | (A x).Nonempty}` of a multivalued operator
`A : E → Set E`. -/
def dom (A : E → Set E) : Set E := {x | (A x).Nonempty}

/-- Defining formula for `dom`. -/
theorem dom_def (A : E → Set E) : dom A = {x | (A x).Nonempty} := rfl

/-- Membership in the effective domain `dom A`. -/
@[simp, grind =]
theorem mem_dom_iff {A : E → Set E} {x : E} : x ∈ dom A ↔ (A x).Nonempty := Iff.rfl

/-- Embeds a single-valued partial operator `(D, L)` as the multivalued operator sending `x ∈ D` to
`{L x}` and `x ∉ D` to `∅`. -/
def ofPartFun (D : Set E) (L : E → E) (x : E) : Set E := {u | x ∈ D ∧ u = L x}

/-- Defining formula for `ofPartFun`. -/
theorem ofPartFun_def (D : Set E) (L : E → E) (x : E) :
    ofPartFun D L x = {u | x ∈ D ∧ u = L x} := rfl

/-- Pointwise `if-then-else` representation of `ofPartFun D L x`. -/
theorem ofPartFun_eq_ite (D : Set E) (L : E → E) (x : E) [Decidable (x ∈ D)] :
    ofPartFun D L x = if x ∈ D then {L x} else ∅ := by
  ext u
  split_ifs with hx <;> simp [ofPartFun_def, hx]

/-- Membership in `ofPartFun D L x`. -/
@[simp, grind =]
theorem mem_ofPartFun_iff {D : Set E} {L : E → E} {x u : E} :
    u ∈ ofPartFun D L x ↔ x ∈ D ∧ u = L x := Iff.rfl

/-- The effective domain of `ofPartFun D L` is `D`. -/
@[simp, grind =]
theorem dom_ofPartFun (D : Set E) (L : E → E) : dom (ofPartFun D L) = D := by
  ext x
  simp [mem_dom_iff, Set.Nonempty]

/-- Embeds an everywhere-defined single-valued operator `L : E → E` as `x ↦ {L x}`. -/
def ofFun (L : E → E) (x : E) : Set E := {L x}

/-- Defining formula for `ofFun`. -/
theorem ofFun_def (L : E → E) (x : E) : ofFun L x = {L x} := rfl

/-- Membership in `ofFun L x`. -/
@[simp, grind =]
theorem mem_ofFun_iff {L : E → E} {x u : E} : u ∈ ofFun L x ↔ u = L x := Set.mem_singleton_iff

/-- The effective domain of `ofFun L` is `Set.univ`. -/
@[simp, grind =]
theorem dom_ofFun (L : E → E) : dom (ofFun L) = Set.univ := by
  ext x
  simp [mem_dom_iff, ofFun_def]

/-- Restricting `L` to `Set.univ` recovers `ofFun L`. -/
@[simp, grind =]
theorem ofPartFun_univ (L : E → E) : ofPartFun Set.univ L = ofFun L := by
  ext x u
  simp

end Operators

/-! ### Accretive operators, Kato's characterization, and closure properties -/

section Accretive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multivalued operator `A : E → Set E` on a real normed space `E` is **accretive** if
`‖x - y‖ ≤ ‖x - y + t • (u - v)‖` for all `u ∈ A x`, `v ∈ A y`, and `t > 0`. -/
def IsAccretive (A : E → Set E) : Prop :=
  ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → ∀ ⦃t : ℝ⦄, 0 < t → ‖x - y‖ ≤ ‖x - y + t • (u - v)‖

/-- Defining characterization of `IsAccretive`. -/
theorem isAccretive_def {A : E → Set E} :
    IsAccretive A ↔
      ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → ∀ ⦃t : ℝ⦄, 0 < t → ‖x - y‖ ≤ ‖x - y + t • (u - v)‖ :=
  Iff.rfl

/-- Unfolding equivalence for `IsAccretive`. -/
@[simp, grind =]
theorem isAccretive_iff {A : E → Set E} :
    IsAccretive A ↔
      ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → ∀ ⦃t : ℝ⦄, 0 < t → ‖x - y‖ ≤ ‖x - y + t • (u - v)‖ :=
  Iff.rfl

/-- Nonnegative-step accretivity inequality (`0 ≤ t`). -/
theorem IsAccretive.norm_sub_le {A : E → Set E} (hA : IsAccretive A) {x y u v : E}
    (hu : u ∈ A x) (hv : v ∈ A y) {t : ℝ} (ht : 0 ≤ t) :
    ‖x - y‖ ≤ ‖x - y + t • (u - v)‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact hA hu hv ht_pos

/-- Pointwise Kato equivalence: `‖k‖ ≤ ‖k + t • z‖` holds for all `t > 0` if and only if
`0 ≤ upperSemiInner z k`. -/
theorem forall_pos_norm_le_iff_upperSemiInner_nonneg {z k : E} :
    (∀ ⦃t : ℝ⦄, 0 < t → ‖k‖ ≤ ‖k + t • z‖) ↔ 0 ≤ upperSemiInner z k := by
  rw [le_upperSemiInner_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
  rw [le_div_iff₀ ht, zero_mul, sub_nonneg]

/-- **Kato's semi-inner characterization of accretivity**: `A` is accretive if and only if
`0 ≤ upperSemiInner (u - v) (x - y)` for all `u ∈ A x` and `v ∈ A y`. -/
theorem isAccretive_iff_upperSemiInner_nonneg {A : E → Set E} :
    IsAccretive A ↔ ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → 0 ≤ upperSemiInner (u - v) (x - y) := by
  rw [isAccretive_def]
  exact forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_pos_norm_le_iff_upperSemiInner_nonneg

/-- Forward Kato inequality `0 ≤ upperSemiInner (u - v) (x - y)` for an accretive operator. -/
theorem IsAccretive.upperSemiInner_nonneg {A : E → Set E} (hA : IsAccretive A)
    {x y u v : E} (hu : u ∈ A x) (hv : v ∈ A y) :
    0 ≤ upperSemiInner (u - v) (x - y) :=
  isAccretive_iff_upperSemiInner_nonneg.mp hA hu hv

/-- Norm characterization of accretivity for a partial single-valued operator `ofPartFun D L`. -/
theorem isAccretive_ofPartFun_iff {D : Set E} {L : E → E} :
    IsAccretive (ofPartFun D L) ↔
      ∀ ⦃x : E⦄, x ∈ D → ∀ ⦃y : E⦄, y ∈ D → ∀ ⦃t : ℝ⦄, 0 < t →
        ‖x - y‖ ≤ ‖x - y + t • (L x - L y)‖ := by
  simp only [isAccretive_iff, mem_ofPartFun_iff]
  constructor
  · intro h x hx y hy t ht
    exact h ⟨hx, rfl⟩ ⟨hy, rfl⟩ ht
  · rintro h x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩ t ht
    exact h hx hy ht

/-- Kato semi-inner characterization of accretivity for `ofPartFun D L`. -/
theorem isAccretive_ofPartFun_iff_upperSemiInner_nonneg {D : Set E} {L : E → E} :
    IsAccretive (ofPartFun D L) ↔
      ∀ ⦃x : E⦄, x ∈ D → ∀ ⦃y : E⦄, y ∈ D → 0 ≤ upperSemiInner (L x - L y) (x - y) := by
  rw [isAccretive_iff_upperSemiInner_nonneg]
  simp only [mem_ofPartFun_iff]
  constructor
  · intro h x hx y hy
    exact h ⟨hx, rfl⟩ ⟨hy, rfl⟩
  · rintro h x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    exact h hx hy

/-- Norm characterization of accretivity for an everywhere-defined single-valued operator
`ofFun L`. -/
theorem isAccretive_ofFun_iff {L : E → E} :
    IsAccretive (ofFun L) ↔ ∀ x y : E, ∀ ⦃t : ℝ⦄, 0 < t → ‖x - y‖ ≤ ‖x - y + t • (L x - L y)‖ := by
  rw [← ofPartFun_univ, isAccretive_ofPartFun_iff]
  simp

/-- Kato semi-inner characterization of accretivity for `ofFun L`. -/
theorem isAccretive_ofFun_iff_upperSemiInner_nonneg {L : E → E} :
    IsAccretive (ofFun L) ↔ ∀ x y : E, 0 ≤ upperSemiInner (L x - L y) (x - y) := by
  rw [← ofPartFun_univ, isAccretive_ofPartFun_iff_upperSemiInner_nonneg]
  simp

/-- Scaling the values of an accretive relation by `c ≥ 0` preserves accretivity. -/
theorem IsAccretive.image_smul {A : E → Set E} (hA : IsAccretive A) {c : ℝ} (hc : 0 ≤ c) :
    IsAccretive (fun x ↦ (c • ·) '' A x) := by
  rw [isAccretive_iff_upperSemiInner_nonneg]
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  rw [← smul_sub, upperSemiInner_smul_left hc]
  exact mul_nonneg hc (hA.upperSemiInner_nonneg hu hv)

/-- Nonnegative scalar multiple `c • A` (`0 ≤ c`) of an accretive relation is accretive. -/
theorem IsAccretive.smul {A : E → Set E} (hA : IsAccretive A) {c : ℝ} (hc : 0 ≤ c) :
    IsAccretive (c • A) :=
  hA.image_smul hc

/-- Sub-relations of an accretive relation are accretive. -/
theorem IsAccretive.mono {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) (hB : IsAccretive B) :
    IsAccretive A :=
  fun _ _ _ _ hu hv _ ht ↦ hB (hAB _ hu) (hAB _ hv) ht

/-- **Graphical approximation closure of accretivity**: if `Aseq i` is accretive for every `i` and
every pair `(x, u)` with `u ∈ A x` is the limit along a nonempty filter `l` of `(xseq i, useq i)`
with `useq i ∈ Aseq i (xseq i)`, then `A` is accretive. -/
theorem isAccretive_of_approx {ι : Type*} {l : Filter ι} [l.NeBot]
    {Aseq : ι → E → Set E} {A : E → Set E} (hAseq : ∀ i, IsAccretive (Aseq i))
    (happrox : ∀ ⦃x u : E⦄, u ∈ A x →
      ∃ xseq useq : ι → E, (∀ i, useq i ∈ Aseq i (xseq i)) ∧
        Filter.Tendsto xseq l (nhds x) ∧ Filter.Tendsto useq l (nhds u)) :
    IsAccretive A := by
  rw [isAccretive_iff_upperSemiInner_nonneg]
  intro x y u v hu hv
  obtain ⟨xseq, useq, hxu, hx_lim, hu_lim⟩ := happrox hu
  obtain ⟨yseq, vseq, hyv, hy_lim, hv_lim⟩ := happrox hv
  exact nonneg_upperSemiInner_of_tendsto (hu_lim.sub hv_lim) (hx_lim.sub hy_lim) fun i ↦
    (hAseq i).upperSemiInner_nonneg (hxu i) (hyv i)

end Accretive

section InnerProductAccretive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a real inner-product space `H`, accretivity coincides with monotonicity
`0 ≤ ⟪u - v, x - y⟫_ℝ`. -/
theorem isAccretive_iff_inner_nonneg {A : H → Set H} :
    IsAccretive A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ := by
  rw [isAccretive_iff_upperSemiInner_nonneg]
  refine forall₄_congr fun x y u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact upperSemiInner_nonneg_iff_inner_nonneg

/-- Inner-product monotonicity characterization of accretivity for `ofPartFun D L`. -/
theorem isAccretive_ofPartFun_iff_inner_nonneg {D : Set H} {L : H → H} :
    IsAccretive (ofPartFun D L) ↔
      ∀ ⦃x : H⦄, x ∈ D → ∀ ⦃y : H⦄, y ∈ D → 0 ≤ ⟪L x - L y, x - y⟫_ℝ := by
  rw [isAccretive_ofPartFun_iff_upperSemiInner_nonneg]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ upperSemiInner_nonneg_iff_inner_nonneg

end InnerProductAccretive

/-! ### Range conditions, resolvent contractions, Kobayashi's step, and $m$-accretivity -/

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **resolvent range** `Ran(I + t A) := {z | ∃ x, ∃ u ∈ A x, x + t • u = z}`. -/
def resolventRange (A : E → Set E) (t : ℝ) : Set E :=
  {z | ∃ x, ∃ u ∈ A x, x + t • u = z}

/-- Defining formula for `resolventRange`. -/
theorem resolventRange_def (A : E → Set E) (t : ℝ) :
    resolventRange A t = {z | ∃ x, ∃ u ∈ A x, x + t • u = z} :=
  rfl

/-- Membership in `resolventRange A t`. -/
@[simp, grind =]
theorem mem_resolventRange_iff {A : E → Set E} {t : ℝ} {z : E} :
    z ∈ resolventRange A t ↔ ∃ x, ∃ u ∈ A x, x + t • u = z := Iff.rfl

/-- Witness constructor `x + t • u ∈ resolventRange A t` for `u ∈ A x`. -/
theorem mem_resolventRange_of_mem {A : E → Set E} {x u : E} (hu : u ∈ A x) (t : ℝ) :
    x + t • u ∈ resolventRange A t := ⟨x, u, hu, rfl⟩

/-- **Subset-invariant range condition** on `C ⊆ E`: for every `t > 0` and `z ∈ C`, there exist
`x ∈ C` and `u ∈ A x` with `x + t • u = z`. -/
def HasRangeConditionOn (A : E → Set E) (C : Set E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ z ∈ C, ∃ x ∈ C, ∃ u ∈ A x, x + t • u = z

/-- Defining characterization of `HasRangeConditionOn`. -/
theorem hasRangeConditionOn_def {A : E → Set E} {C : Set E} :
    HasRangeConditionOn A C ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ z ∈ C, ∃ x ∈ C, ∃ u ∈ A x, x + t • u = z :=
  Iff.rfl

/-- Unfolding equivalence for `HasRangeConditionOn`. -/
@[simp, grind =]
theorem hasRangeConditionOn_iff {A : E → Set E} {C : Set E} :
    HasRangeConditionOn A C ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ z ∈ C, ∃ x ∈ C, ∃ u ∈ A x, x + t • u = z :=
  Iff.rfl

/-- A multivalued operator `A : E → Set E` is **$m$-accretive** if it is accretive and
`resolventRange A t = Set.univ` for every `t > 0`. -/
def IsMAccretive (A : E → Set E) : Prop :=
  IsAccretive A ∧ ∀ ⦃t : ℝ⦄, 0 < t → resolventRange A t = Set.univ

/-- Defining characterization of `IsMAccretive`. -/
theorem isMAccretive_def {A : E → Set E} :
    IsMAccretive A ↔ IsAccretive A ∧ ∀ ⦃t : ℝ⦄, 0 < t → resolventRange A t = Set.univ := Iff.rfl

/-- Unfolding equivalence for `IsMAccretive`. -/
@[simp, grind =]
theorem isMAccretive_iff {A : E → Set E} :
    IsMAccretive A ↔ IsAccretive A ∧ ∀ ⦃t : ℝ⦄, 0 < t → resolventRange A t = Set.univ := Iff.rfl

/-- Extracts `IsAccretive A` from `IsMAccretive A`. -/
theorem IsMAccretive.isAccretive {A : E → Set E} (hA : IsMAccretive A) : IsAccretive A :=
  hA.1

/-- Surjectivity `resolventRange A t = Set.univ` for `0 < t` when `IsMAccretive A`. -/
theorem IsMAccretive.resolventRange_eq_univ {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) : resolventRange A t = Set.univ :=
  hA.2 ht

/-- For `hA : IsMAccretive A`, `0 < t`, and `z : E`, there exist `x` and `u ∈ A x` with
`x + t • u = z`. -/
theorem IsMAccretive.exists_resolvent {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) (z : E) : ∃ x, ∃ u ∈ A x, x + t • u = z := by
  have hz : z ∈ resolventRange A t := by rw [hA.resolventRange_eq_univ ht]; trivial
  exact hz

/-- Every $m$-accretive operator satisfies `HasRangeConditionOn A Set.univ`. -/
theorem IsMAccretive.hasRangeConditionOn_univ {A : E → Set E} (hA : IsMAccretive A) :
    HasRangeConditionOn A Set.univ := by
  intro t ht z _
  obtain ⟨x, u, hu, hx⟩ := hA.exists_resolvent ht z
  exact ⟨x, Set.mem_univ x, u, hu, hx⟩

/-- Equivalence `IsMAccretive A ↔ IsAccretive A ∧ HasRangeConditionOn A Set.univ`. -/
theorem isMAccretive_iff_hasRangeConditionOn_univ {A : E → Set E} :
    IsMAccretive A ↔ IsAccretive A ∧ HasRangeConditionOn A Set.univ := by
  refine ⟨fun hA ↦ ⟨hA.isAccretive, hA.hasRangeConditionOn_univ⟩, fun ⟨hA, hR⟩ ↦ ⟨hA, ?_⟩⟩
  intro t ht
  ext z
  simp only [mem_resolventRange_iff, Set.mem_univ, iff_true]
  obtain ⟨x, _, u, hu, hx⟩ := hR ht z (Set.mem_univ z)
  exact ⟨x, u, hu, hx⟩

/-- **Resolvent $1$-Lipschitz contraction**: if `A` is accretive, `0 ≤ t`, `u ∈ A x`, `v ∈ A y`,
`x + t • u = z₁`, and `y + t • v = z₂`, then `‖x - y‖ ≤ ‖z₁ - z₂‖`. -/
theorem IsAccretive.norm_sub_le_of_resolvent {A : E → Set E} (hA : IsAccretive A)
    {x y u v z₁ z₂ : E} {t : ℝ} (ht : 0 ≤ t) (hu : u ∈ A x) (hv : v ∈ A y)
    (hx : x + t • u = z₁) (hy : y + t • v = z₂) :
    ‖x - y‖ ≤ ‖z₁ - z₂‖ := by
  have heq : x - y + t • (u - v) = z₁ - z₂ := by
    rw [← hx, ← hy, smul_sub]
    abel
  simpa [heq] using hA.norm_sub_le hu hv ht

/-- Single-valuedness of the resolvent state `x` for an accretive operator (`0 ≤ t`). -/
theorem IsAccretive.resolvent_unique {A : E → Set E} (hA : IsAccretive A)
    {x₁ x₂ u₁ u₂ z : E} {t : ℝ} (ht : 0 ≤ t) (hu₁ : u₁ ∈ A x₁) (hu₂ : u₂ ∈ A x₂)
    (h₁ : x₁ + t • u₁ = z) (h₂ : x₂ + t • u₂ = z) :
    x₁ = x₂ := by
  have hnorm := hA.norm_sub_le_of_resolvent ht hu₁ hu₂ h₁ h₂
  rw [sub_self, norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- For `0 < t`, both the resolvent state `x` and Yosida section `u` solving `x + t • u = z`
(`u ∈ A x`) are unique. -/
theorem IsAccretive.resolvent_section_unique {A : E → Set E} (hA : IsAccretive A)
    {x₁ x₂ u₁ u₂ z : E} {t : ℝ} (ht : 0 < t) (hu₁ : u₁ ∈ A x₁) (hu₂ : u₂ ∈ A x₂)
    (h₁ : x₁ + t • u₁ = z) (h₂ : x₂ + t • u₂ = z) :
    x₁ = x₂ ∧ u₁ = u₂ := by
  have hx : x₁ = x₂ := hA.resolvent_unique ht.le hu₁ hu₂ h₁ h₂
  refine ⟨hx, ?_⟩
  subst hx
  have htu : t • u₁ = t • u₂ := add_left_cancel (h₁.trans h₂.symm)
  exact smul_right_injective E ht.ne' htu

/-- Under `IsAccretive A` and `HasRangeConditionOn A C`, every `z ∈ C` and `0 < t` admits a unique
`x ∈ C` solving `∃ u ∈ A x, x + t • u = z`. -/
theorem HasRangeConditionOn.exists_unique_mem {A : E → Set E} {C : Set E}
    (hC : HasRangeConditionOn A C) (hA : IsAccretive A) {t : ℝ} (ht : 0 < t)
    {z : E} (hz : z ∈ C) :
    ∃! x, x ∈ C ∧ ∃ u ∈ A x, x + t • u = z := by
  obtain ⟨x, hxC, u, hu, hx⟩ := hC ht z hz
  refine ⟨x, ⟨hxC, u, hu, hx⟩, ?_⟩
  rintro x' ⟨_, u', hu', hx'⟩
  exact hA.resolvent_unique ht.le hu' hu hx' hx

/-- **Kobayashi's single-step resolvent inequality (semi-inner bracket form)**: if `A` is
accretive, `u ∈ A x`, `v ∈ A y`, `0 < lam`, `0 < mu`, `x - x₀ + lam • u = lam • f`, and
`y - y₀ + mu • v = mu • g`, then
`(lam + mu) * ‖x - y‖ ≤ mu * ‖x₀ - y‖ + lam * ‖x - y₀‖ + lam * mu * ⟨f - g, x - y⟩₊`. -/
theorem IsAccretive.kobayashi_step_upperSemiInner {A : E → Set E} (hA : IsAccretive A)
    {x y x₀ y₀ u v f g : E} {lam mu : ℝ}
    (hu : u ∈ A x) (hv : v ∈ A y) (hlam : 0 < lam) (hmu : 0 < mu)
    (hx : x - x₀ + lam • u = lam • f) (hy : y - y₀ + mu • v = mu • g) :
    (lam + mu) * ‖x - y‖ ≤
      mu * ‖x₀ - y‖ + lam * ‖x - y₀‖ + lam * mu * upperSemiInner (f - g) (x - y) := by
  have hu_eq : u = lam⁻¹ • (x₀ - x) + f := by
    have h1 : lam • u = (x₀ - x) + lam • f := by
      calc
        lam • u = (x - x₀ + lam • u) - (x - x₀) := by abel
        _ = lam • f - (x - x₀) := by rw [hx]
        _ = (x₀ - x) + lam • f := by abel
    calc
      u = lam⁻¹ • (lam • u) := by rw [inv_smul_smul₀ hlam.ne']
      _ = lam⁻¹ • ((x₀ - x) + lam • f) := by rw [h1]
      _ = lam⁻¹ • (x₀ - x) + f := by rw [smul_add, inv_smul_smul₀ hlam.ne']
  have hv_eq : v = mu⁻¹ • (y₀ - y) + g := by
    have h1 : mu • v = (y₀ - y) + mu • g := by
      calc
        mu • v = (y - y₀ + mu • v) - (y - y₀) := by abel
        _ = mu • g - (y - y₀) := by rw [hy]
        _ = (y₀ - y) + mu • g := by abel
    calc
      v = mu⁻¹ • (mu • v) := by rw [inv_smul_smul₀ hmu.ne']
      _ = mu⁻¹ • ((y₀ - y) + mu • g) := by rw [h1]
      _ = mu⁻¹ • (y₀ - y) + g := by rw [smul_add, inv_smul_smul₀ hmu.ne']
  let k : E := x - y
  have huv : u - v = (lam⁻¹ • ((x₀ - y) - k) + mu⁻¹ • ((x - y₀) - k)) + (f - g) := by
    rw [hu_eq, hv_eq]
    dsimp [k]
    simp only [smul_sub]
    abel
  have hkato : 0 ≤ upperSemiInner (u - v) k := hA.upperSemiInner_nonneg hu hv
  have hsub :
      upperSemiInner (u - v) k ≤
        lam⁻¹ * (‖x₀ - y‖ - ‖k‖) + mu⁻¹ * (‖x - y₀‖ - ‖k‖) + upperSemiInner (f - g) k := by
    rw [huv]
    calc
      upperSemiInner ((lam⁻¹ • ((x₀ - y) - k) + mu⁻¹ • ((x - y₀) - k)) + (f - g)) k
        ≤ upperSemiInner (lam⁻¹ • ((x₀ - y) - k) + mu⁻¹ • ((x - y₀) - k)) k +
            upperSemiInner (f - g) k :=
          upperSemiInner_add_le _ _ k
      _ ≤ (upperSemiInner (lam⁻¹ • ((x₀ - y) - k)) k +
            upperSemiInner (mu⁻¹ • ((x - y₀) - k)) k) + upperSemiInner (f - g) k := by
          gcongr
          exact upperSemiInner_add_le _ _ k
      _ = (lam⁻¹ * (upperSemiInner (x₀ - y) k - ‖k‖) +
            mu⁻¹ * (upperSemiInner (x - y₀) k - ‖k‖)) + upperSemiInner (f - g) k := by
          rw [upperSemiInner_smul_left (inv_nonneg.mpr hlam.le),
            upperSemiInner_smul_left (inv_nonneg.mpr hmu.le),
            upperSemiInner_sub_self, upperSemiInner_sub_self]
      _ ≤ lam⁻¹ * (‖x₀ - y‖ - ‖k‖) + mu⁻¹ * (‖x - y₀‖ - ‖k‖) + upperSemiInner (f - g) k := by
          have hlam_inv : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
          have hmu_inv : 0 ≤ mu⁻¹ := inv_nonneg.mpr hmu.le
          have h1 := mul_le_mul_of_nonneg_left
            (sub_le_sub_right (upperSemiInner_le_norm (x₀ - y) k) ‖k‖) hlam_inv
          have h2 := mul_le_mul_of_nonneg_left
            (sub_le_sub_right (upperSemiInner_le_norm (x - y₀) k) ‖k‖) hmu_inv
          linarith
  have h0 : 0 ≤ lam⁻¹ * (‖x₀ - y‖ - ‖k‖) + mu⁻¹ * (‖x - y₀‖ - ‖k‖) + upperSemiInner (f - g) k :=
    hkato.trans hsub
  have hmul := mul_le_mul_of_nonneg_left h0 (mul_pos hlam hmu).le
  have hident :
      (lam * mu) *
          (lam⁻¹ * (‖x₀ - y‖ - ‖k‖) + mu⁻¹ * (‖x - y₀‖ - ‖k‖) + upperSemiInner (f - g) k) =
        mu * (‖x₀ - y‖ - ‖k‖) + lam * (‖x - y₀‖ - ‖k‖) + lam * mu * upperSemiInner (f - g) k := by
    field_simp [hlam.ne', hmu.ne']
  rw [mul_zero, hident] at hmul
  dsimp [k] at hmul
  linarith

/-- **Kobayashi's single-step resolvent inequality (norm form)**: if `A` is accretive, `u ∈ A x`,
`v ∈ A y`, `0 < lam`, `0 < mu`, `x - x₀ + lam • u = lam • f`, and `y - y₀ + mu • v = mu • g`, then
`(lam + mu) * ‖x - y‖ ≤ mu * ‖x₀ - y‖ + lam * ‖x - y₀‖ + lam * mu * ‖f - g‖`. -/
theorem IsAccretive.kobayashi_step {A : E → Set E} (hA : IsAccretive A)
    {x y x₀ y₀ u v f g : E} {lam mu : ℝ}
    (hu : u ∈ A x) (hv : v ∈ A y) (hlam : 0 < lam) (hmu : 0 < mu)
    (hx : x - x₀ + lam • u = lam • f) (hy : y - y₀ + mu • v = mu • g) :
    (lam + mu) * ‖x - y‖ ≤ mu * ‖x₀ - y‖ + lam * ‖x - y₀‖ + lam * mu * ‖f - g‖ := by
  have h1 := hA.kobayashi_step_upperSemiInner hu hv hlam hmu hx hy
  have h2 : lam * mu * upperSemiInner (f - g) (x - y) ≤ lam * mu * ‖f - g‖ :=
    mul_le_mul_of_nonneg_left (upperSemiInner_le_norm (f - g) (x - y)) (mul_pos hlam hmu).le
  linarith

/-- The canonical global **resolvent** `J_t z = (I + t A)⁻¹ z` of an $m$-accretive operator `A`
for `t > 0` (equal to the identity `z` for `t ≤ 0`). -/
noncomputable def IsMAccretive.resolvent {A : E → Set E} (hA : IsMAccretive A)
    (t : ℝ) (z : E) : E :=
  if ht : 0 < t then (hA.exists_resolvent ht z).choose else z

/-- Defining formula for `IsMAccretive.resolvent`. -/
theorem IsMAccretive.resolvent_def {A : E → Set E} (hA : IsMAccretive A) (t : ℝ) (z : E) :
    hA.resolvent t z = if ht : 0 < t then (hA.exists_resolvent ht z).choose else z :=
  rfl

/-- At step `t = 0`, `hA.resolvent 0` is the identity map. -/
@[simp, grind =]
theorem IsMAccretive.resolvent_zero {A : E → Set E} (hA : IsMAccretive A) (z : E) :
    hA.resolvent 0 z = z := by
  simp [IsMAccretive.resolvent_def]

/-- Specification of `hA.resolvent t z` for `0 < t`: there exists `u ∈ A (hA.resolvent t z)` such
that `hA.resolvent t z + t • u = z`. -/
theorem IsMAccretive.resolvent_spec {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) (z : E) :
    ∃ u ∈ A (hA.resolvent t z), hA.resolvent t z + t • u = z := by
  simp only [IsMAccretive.resolvent_def, ht, ↓reduceDIte]
  exact (hA.exists_resolvent ht z).choose_spec

/-- For `0 < t`, `hA.resolvent t z` lies in the effective domain `dom A`. -/
theorem IsMAccretive.resolvent_mem_dom {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) (z : E) :
    hA.resolvent t z ∈ dom A := by
  obtain ⟨u, hu, _⟩ := hA.resolvent_spec ht z
  exact ⟨u, hu⟩

/-- Uniqueness elimination for `hA.resolvent t z` (`0 < t`): if `u ∈ A x` and `x + t • u = z`,
then `hA.resolvent t z = x`. -/
theorem IsMAccretive.resolvent_eq_of_mem {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) {x u z : E} (hu : u ∈ A x) (hx : x + t • u = z) :
    hA.resolvent t z = x := by
  obtain ⟨u₀, hu₀, hx₀⟩ := hA.resolvent_spec ht z
  exact hA.isAccretive.resolvent_unique ht.le hu₀ hu hx₀ hx

/-- Characterization `hA.resolvent t z = x ↔ ∃ u ∈ A x, x + t • u = z` for `0 < t`. -/
theorem IsMAccretive.resolvent_eq_iff {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) {z x : E} :
    hA.resolvent t z = x ↔ ∃ u ∈ A x, x + t • u = z := by
  constructor
  · rintro rfl
    exact hA.resolvent_spec ht z
  · rintro ⟨u, hu, hx⟩
    exact hA.resolvent_eq_of_mem ht hu hx

/-- Norm contraction `‖hA.resolvent t z₁ - hA.resolvent t z₂‖ ≤ ‖z₁ - z₂‖` for `0 < t`. -/
theorem IsMAccretive.norm_resolvent_sub_le {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) (z₁ z₂ : E) :
    ‖hA.resolvent t z₁ - hA.resolvent t z₂‖ ≤ ‖z₁ - z₂‖ := by
  obtain ⟨u₁, hu₁, hx₁⟩ := hA.resolvent_spec ht z₁
  obtain ⟨u₂, hu₂, hx₂⟩ := hA.resolvent_spec ht z₂
  exact hA.isAccretive.norm_sub_le_of_resolvent ht.le hu₁ hu₂ hx₁ hx₂

/-- For `0 < t`, `hA.resolvent t` is $1$-Lipschitz on `E`. -/
theorem IsMAccretive.lipschitzWith_one_resolvent {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) :
    LipschitzWith 1 (hA.resolvent t) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simpa [dist_eq_norm] using hA.norm_resolvent_sub_le ht z₁ z₂

/-- For `0 < t`, `hA.resolvent t` is continuous on `E`. -/
theorem IsMAccretive.continuous_resolvent {A : E → Set E} (hA : IsMAccretive A)
    {t : ℝ} (ht : 0 < t) :
    Continuous (hA.resolvent t) :=
  (hA.lipschitzWith_one_resolvent ht).continuous

/-- **Graph closedness of $m$-accretive operators**: if `A` is $m$-accretive, then `graph A` is
closed in `E × E`. -/
theorem IsMAccretive.isClosed_graph {A : E → Set E} (hA : IsMAccretive A) :
    IsClosed (graph A) := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, u⟩ hxu
  obtain ⟨x₀, u₀, hu₀, hx₀⟩ := hA.exists_resolvent zero_lt_one (x + (1 : ℝ) • u)
  have hx_eq : x = x₀ := by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨⟨x', u'⟩, hmem, hdist⟩ := Metric.mem_closure_iff.mp hxu (ε / 3) (by positivity)
    rw [Prod.dist_eq] at hdist
    have hdx : ‖x - x'‖ < ε / 3 := by
      simpa [dist_eq_norm] using (le_max_left (dist x x') (dist u u')).trans_lt (by
        simpa [dist_comm] using hdist)
    have hdu : ‖u - u'‖ < ε / 3 := by
      simpa [dist_eq_norm] using (le_max_right (dist x x') (dist u u')).trans_lt (by
        simpa [dist_comm] using hdist)
    have hres : ‖x' - x₀‖ ≤ ‖(x' + (1 : ℝ) • u') - (x + (1 : ℝ) • u)‖ :=
      hA.isAccretive.norm_sub_le_of_resolvent zero_le_one hmem hu₀ rfl hx₀
    have hsum : ‖(x' + (1 : ℝ) • u') - (x + (1 : ℝ) • u)‖ ≤ ‖x - x'‖ + ‖u - u'‖ := by
      have heq : (x' + (1 : ℝ) • u') - (x + (1 : ℝ) • u) = (x' - x) + (u' - u) := by
        simp only [one_smul]
        abel
      rw [heq, norm_sub_rev x x', norm_sub_rev u u']
      exact norm_add_le _ _
    calc
      dist x x₀ ≤ dist x x' + dist x' x₀ := dist_triangle x x' x₀
      _ = ‖x - x'‖ + ‖x' - x₀‖ := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ ‖x - x'‖ + (‖x - x'‖ + ‖u - u'‖) := by linarith
      _ ≤ ε := by linarith
  subst hx_eq
  have hu_eq : u = u₀ := by
    simpa [one_smul] using (add_left_cancel hx₀).symm
  simpa [hu_eq] using hu₀

/-- Sequential/filter graph closedness for an $m$-accretive operator: if `xseq i → x`,
`useq i → u` along a nonempty filter `l`, and `useq i ∈ A (xseq i)` eventually, then `u ∈ A x`. -/
theorem IsMAccretive.mem_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : E → Set E} (hA : IsMAccretive A) {xseq useq : ι → E} {x u : E}
    (hx : Filter.Tendsto xseq l (nhds x)) (hu : Filter.Tendsto useq l (nhds u))
    (hmem : ∀ᶠ i in l, useq i ∈ A (xseq i)) :
    u ∈ A x :=
  hA.isClosed_graph.mem_of_tendsto (hx.prodMk_nhds hu) hmem

end Resolvent

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section RealWitnesses

/-- Every monotone function `f : ℝ → ℝ` induces an accretive operator `ofFun f` on `ℝ`. -/
theorem isAccretive_ofFun_of_monotone {f : ℝ → ℝ} (hf : Monotone f) :
    IsAccretive (ofFun f) := by
  rw [isAccretive_ofFun_iff]
  intro x y t ht
  have hprod : 0 ≤ (x - y) * (f x - f y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hf hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hf hyx))
  have hsq : |x - y| ^ 2 ≤ |x - y + t * (f x - f y)| ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (t * (f x - f y))]
  have habs : |x - y| ≤ |x - y + t * (f x - f y)| :=
    le_of_sq_le_sq hsq (abs_nonneg _)
  simpa [Real.norm_eq_abs, smul_eq_mul] using habs

/-- The cubic operator `x ↦ {x ^ 3}` on `ℝ` is accretive. -/
theorem isAccretive_cubicReal : IsAccretive (ofFun fun x : ℝ ↦ x ^ 3) := by
  refine isAccretive_ofFun_of_monotone fun x y hxy ↦ ?_
  nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]

/-- Positive single-valued nonlinear witness: `x ↦ {x ^ 3}` is $m$-accretive on `ℝ`. -/
theorem isMAccretive_cubicReal : IsMAccretive (ofFun fun x : ℝ ↦ x ^ 3) := by
  refine ⟨isAccretive_cubicReal, fun t ht ↦ ?_⟩
  ext z
  simp only [mem_resolventRange_iff, mem_ofFun_iff, exists_eq_left, Set.mem_univ, iff_true]
  let R : ℝ := |z| + 1
  have hR_pos : 0 ≤ R := by positivity
  have hlo : -R + t • (-R) ^ 3 ≤ z := by
    have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR_pos 3
    have h1 : -R ≤ z := by
      have := neg_abs_le z
      dsimp [R]
      linarith
    simp only [smul_eq_mul]
    have hneg : (-R) ^ 3 = -(R ^ 3) := by ring
    rw [hneg]
    nlinarith
  have hhi : z ≤ R + t • R ^ 3 := by
    have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR_pos 3
    have h1 : z ≤ R := by
      have := le_abs_self z
      dsimp [R]
      linarith
    simp only [smul_eq_mul]
    nlinarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x + t • x ^ 3) (Set.Icc (-R) R) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- The multivalued signum relation on `ℝ`, equal to `{-1}` for `x < 0`, `[-1, 1]` for `x = 0`, and
`{1}` for `0 < x`. -/
def realSignum (x : ℝ) : Set ℝ :=
  {u | (x < 0 → u = -1) ∧ (0 < x → u = 1) ∧ u ∈ Set.Icc (-1) 1}

/-- Defining formula for `realSignum`. -/
theorem realSignum_def (x : ℝ) :
    realSignum x = {u | (x < 0 → u = -1) ∧ (0 < x → u = 1) ∧ u ∈ Set.Icc (-1) 1} :=
  rfl

/-- Membership in `realSignum x`. -/
@[simp, grind =]
theorem mem_realSignum_iff {x u : ℝ} :
    u ∈ realSignum x ↔ (x < 0 → u = -1) ∧ (0 < x → u = 1) ∧ u ∈ Set.Icc (-1) 1 := Iff.rfl

/-- `realSignum` is genuinely multivalued at `0`. -/
theorem not_subsingleton_realSignum_zero : ¬ (realSignum 0).Subsingleton := by
  intro hsub
  have hm1 : (-1 : ℝ) ∈ realSignum 0 := by simp
  have hp1 : (1 : ℝ) ∈ realSignum 0 := by simp
  have heq := hsub hm1 hp1
  norm_num at heq

/-- The multivalued signum relation `realSignum` is accretive on `ℝ`. -/
theorem isAccretive_realSignum : IsAccretive realSignum := by
  rw [isAccretive_iff]
  intro x y u v hu hv t ht
  rw [mem_realSignum_iff] at hu hv
  have hprod : 0 ≤ (x - y) * (u - v) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rcases lt_or_ge x 0 with hx0 | hx0
      · have hu_eq : u = -1 := hu.1 hx0
        have hv_ge : -1 ≤ v := hv.2.2.1
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hy0 : 0 < y := hx0.trans_lt hxy
        have hv_eq : v = 1 := hv.2.1 hy0
        have hu_le : u ≤ 1 := hu.2.2.2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp
    · rcases lt_or_ge y 0 with hy0 | hy0
      · have hv_eq : v = -1 := hv.1 hy0
        have hu_ge : -1 ≤ u := hu.2.2.1
        exact mul_nonneg (by linarith) (by linarith)
      · have hx0 : 0 < x := hy0.trans_lt hyx
        have hu_eq : u = 1 := hu.2.1 hx0
        have hv_le : v ≤ 1 := hv.2.2.2
        exact mul_nonneg (by linarith) (by linarith)
  have hsq : |x - y| ^ 2 ≤ |x - y + t * (u - v)| ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (t * (u - v))]
  have habs : |x - y| ≤ |x - y + t * (u - v)| :=
    le_of_sq_le_sq hsq (abs_nonneg _)
  simpa [Real.norm_eq_abs, smul_eq_mul] using habs

/-- Positive multivalued witness: `realSignum` is $m$-accretive on `ℝ`. -/
theorem isMAccretive_realSignum : IsMAccretive realSignum := by
  refine ⟨isAccretive_realSignum, fun t ht ↦ ?_⟩
  ext z
  simp only [mem_resolventRange_iff, Set.mem_univ, iff_true]
  rcases lt_or_ge z (-t) with hlt | hge
  · refine ⟨z + t, -1, ?_, by simp [smul_eq_mul]⟩
    rw [mem_realSignum_iff]
    refine ⟨fun _ ↦ rfl, fun hpos ↦ by linarith, by norm_num⟩
  · rcases lt_or_ge t z with hgt | hle
    · refine ⟨z - t, 1, ?_, by simp [smul_eq_mul]⟩
      rw [mem_realSignum_iff]
      refine ⟨fun hneg ↦ by linarith, fun _ ↦ rfl, by norm_num⟩
    · refine ⟨0, z / t, ?_, ?_⟩
      · rw [mem_realSignum_iff]
        refine ⟨by simp, by simp, ?_, ?_⟩
        · rw [le_div_iff₀ ht]
          linarith
        · rw [div_le_iff₀ ht]
          linarith
      · simp [smul_eq_mul, mul_div_cancel₀ _ ht.ne']

/-- Negative witness: `x ↦ {-x}` is not accretive on `ℝ`. -/
theorem not_isAccretive_negReal : ¬ IsAccretive (ofFun fun x : ℝ ↦ -x) := by
  intro hA
  have h := hA (x := (1 : ℝ)) (y := (0 : ℝ)) (u := (-1 : ℝ)) (v := (0 : ℝ))
    (by simp) (by simp) zero_lt_one
  norm_num at h

/-- Negative witness: `x ↦ {-x}` is not $m$-accretive on `ℝ`. -/
theorem not_isMAccretive_negReal : ¬ IsMAccretive (ofFun fun x : ℝ ↦ -x) :=
  fun hA ↦ not_isAccretive_negReal hA.isAccretive

/-- Non-vacuity witness: there exists a genuinely multivalued $m$-accretive operator on the
nontrivial normed space `ℝ`. -/
theorem exists_isMAccretive_real :
    ∃ A : ℝ → Set ℝ, IsMAccretive A ∧ ¬ (A 0).Subsingleton :=
  ⟨realSignum, isMAccretive_realSignum, not_subsingleton_realSignum_zero⟩

/-- Non-tautology witness: there exists an everywhere-defined operator on `ℝ` failing
`IsAccretive`. -/
theorem exists_not_isAccretive_real :
    ∃ A : ℝ → Set ℝ, dom A = Set.univ ∧ ¬ IsAccretive A :=
  ⟨ofFun fun x : ℝ ↦ -x, dom_ofFun _, not_isAccretive_negReal⟩

end RealWitnesses

end AccretiveOperator
