/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Lower Semianalytic Functions and Epsilon-Optimal Measurable Selection

This module develops lower semianalytic functions $f : X \to A$ from a topological space $X$ into a
preorder $A$—those functions whose strict sublevel sets $\{x \in X \mid f(x) < a\}$ are analytic
for every $a \in A$—together with the Bertsekas–Shreve $\varepsilon$-optimal Borel measurable
selection theorem, proved under standard Lean axioms.

Lower semianalyticity strictly generalizes Borel measurability on Polish spaces and is stable under
the operations occurring in dynamic programming and stochastic optimization, including composition
with continuous and Borel measurable maps, addition and positive finite scaling in
$[0, \infty]$, and projection of parametric infima over arbitrary topological spaces. Every lower
semianalytic function on a Hausdorff space is universally measurable (null-measurable and
almost-everywhere measurable with respect to every $\sigma$-finite—indeed every $s$-finite—measure
on a $\sigma$-algebra containing the open sets). Using Lusin's universal-measurability theorem and
Jankov–von Neumann almost-everywhere measurable uniformization on $\varepsilon$-optimal level
strips, every lower semianalytic cost $c : X \times U \to [0, \infty]$ admits a measurable
$\varepsilon$-optimal selector almost everywhere with respect to any $s$-finite measure on $X$.

## Main definitions

- `MeasureTheory.LowerSemiAnalytic`: predicate asserting that every strict sublevel set
  $\{x \in X \mid f(x) < a\}$ is analytic in $X$, together with
  `MeasureTheory.lowerSemiAnalytic_def`, `MeasureTheory.lowerSemiAnalytic_iff`, and
  `MeasureTheory.LowerSemiAnalytic.analyticSet_lt`.

## Main results

- `MeasureTheory.lowerSemiAnalytic_const`, `Measurable.lowerSemiAnalytic`,
  `Continuous.lowerSemiAnalytic`: inclusions from constant, Borel measurable, and continuous
  functions on Polish spaces.
- `MeasureTheory.LowerSemiAnalytic.nullMeasurableSet_lt`,
  `MeasureTheory.LowerSemiAnalytic.nullMeasurable`,
  `MeasureTheory.LowerSemiAnalytic.aemeasurable`: universal measurability of lower semianalytic
  functions on Hausdorff spaces with respect to every $s$-finite measure.
- `MeasureTheory.LowerSemiAnalytic.comp_continuous`,
  `MeasureTheory.LowerSemiAnalytic.comp_measurable`,
  `MeasureTheory.LowerSemiAnalytic.add`, `MeasureTheory.LowerSemiAnalytic.const_mul`,
  `MeasureTheory.lowerSemiAnalytic_zero_mul`, `MeasureTheory.LowerSemiAnalytic.iInf_fst`,
  `MeasureTheory.LowerSemiAnalytic.iInf_snd`, `MeasureTheory.LowerSemiAnalytic.iInf`: stability
  under continuous and Borel compositions, addition and scaling in $[0, \infty]$, parametric
  infimal projection, and countable pointwise infima.
- `MeasureTheory.LowerSemiAnalytic.exists_measurable_ae_le_iInf_add`: the Bertsekas–Shreve
  $\varepsilon$-optimal measurable selection theorem for lower semianalytic objectives.
- `MeasureTheory.lowerSemiAnalytic_ennrealOfReal`,
  `MeasureTheory.lowerSemiAnalytic_ite_Iic_zero`,
  `MeasureTheory.not_continuous_ite_Iic_zero`,
  `MeasureTheory.exists_not_lowerSemiAnalytic_real`: continuous, discontinuous Borel, and
  non-lower-semianalytic witnesses on $\mathbb{R}$.

## References

* D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
  Academic Press, 1978, Proposition 7.50 and Lemma 7.27, ISBN `0-12-093260-1`, `Zbl 0471.93002`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`,
  `MR1321597`.
* Antonio Terpin, Nicolas Lanzetti, Florian Dörfler, *Dynamic Programming in Probability Spaces
  via Optimal Transport*, arXiv:2302.13550 (2023) (source licensed under CC BY 4.0).

## Tags

lower semianalytic, analytic set, universal measurability, measurable selection, Bertsekas-Shreve
-/

namespace MeasureTheory

public section

noncomputable section

open Set
open scoped ENNReal NNReal

section Core

/-- A function $f : X \to A$ from a topological space into a preorder is *lower semianalytic* if
every strict sublevel set $\{x \in X \mid f(x) < a\}$ is analytic in $X$. -/
@[expose]
def LowerSemiAnalytic {X A : Type*} [TopologicalSpace X] [Preorder A] (f : X → A) : Prop :=
  ∀ a : A, AnalyticSet {x : X | f x < a}

/-- Definitional unfolding of `MeasureTheory.LowerSemiAnalytic`. -/
lemma lowerSemiAnalytic_def {X A : Type*} [TopologicalSpace X] [Preorder A] (f : X → A) :
    LowerSemiAnalytic f = ∀ a : A, AnalyticSet {x : X | f x < a} :=
  rfl

/-- A function $f : X \to A$ is lower semianalytic if and only if every strict sublevel set
$\{x \in X \mid f(x) < a\}$ is analytic. -/
lemma lowerSemiAnalytic_iff {X A : Type*} [TopologicalSpace X] [Preorder A] {f : X → A} :
    LowerSemiAnalytic f ↔ ∀ a : A, AnalyticSet {x : X | f x < a} :=
  Iff.rfl

/-- Every strict sublevel set $\{x \in X \mid f(x) < a\}$ of a lower semianalytic function $f$ is
analytic. -/
lemma LowerSemiAnalytic.analyticSet_lt {X A : Type*} [TopologicalSpace X] [Preorder A]
    {f : X → A} (hf : LowerSemiAnalytic f) (a : A) :
    AnalyticSet {x : X | f x < a} :=
  hf a

/-- Every constant function on a Polish space into a preorder is lower semianalytic. -/
lemma lowerSemiAnalytic_const {X A : Type*} [TopologicalSpace X] [PolishSpace X] [Preorder A]
    (a : A) : LowerSemiAnalytic (fun _ : X ↦ a) := by
  intro b
  by_cases h : a < b
  · simpa [h] using isClosed_univ.analyticSet
  · simpa [h] using analyticSet_empty

/-- Every Borel measurable map from a Polish Borel space into a preordered topological space with
closed order intervals and measurable open sets is lower semianalytic. -/
theorem _root_.Measurable.lowerSemiAnalytic {X A : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [Preorder A] [OrderClosedTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {f : X → A} (hf : Measurable f) :
    LowerSemiAnalytic f := by
  intro a
  have hIio : Set.Iio a = Set.Iic a \ Set.Ici a := by
    ext y
    exact lt_iff_le_not_ge
  have hm : MeasurableSet (Set.Iio a) := by
    rw [hIio]
    exact isClosed_Iic.measurableSet.diff isClosed_Ici.measurableSet
  exact (hf hm).analyticSet

/-- Every continuous map from a Polish space into a preordered topological space with closed order
intervals is lower semianalytic. -/
theorem _root_.Continuous.lowerSemiAnalytic {X A : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace A] [Preorder A] [OrderClosedTopology A] {f : X → A} (hf : Continuous f) :
    LowerSemiAnalytic f := by
  borelize X A
  exact hf.measurable.lowerSemiAnalytic

/-- Every strict sublevel set of a lower semianalytic function on a Hausdorff space is
null-measurable with respect to every $s$-finite measure on a $\sigma$-algebra containing the open
sets. -/
lemma LowerSemiAnalytic.nullMeasurableSet_lt {X A : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Preorder A] {f : X → A}
    (hf : LowerSemiAnalytic f) (μ : Measure X) [SFinite μ] (a : A) :
    NullMeasurableSet {x : X | f x < a} μ :=
  (hf a).nullMeasurableSet μ

/-- Every lower semianalytic function from a Hausdorff space into a second-countable linear order
equipped with the order topology and Borel $\sigma$-algebra is null-measurable for every $s$-finite
measure on a $\sigma$-algebra containing the open sets. -/
theorem LowerSemiAnalytic.nullMeasurable {X A : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LinearOrder A] [TopologicalSpace A]
    [SecondCountableTopology A] [OrderTopology A] [MeasurableSpace A] [BorelSpace A]
    {f : X → A} (hf : LowerSemiAnalytic f) (μ : Measure X) [SFinite μ] :
    NullMeasurable f μ := by
  intro s hs
  have hm : (‹MeasurableSpace A› : MeasurableSpace A) =
      MeasurableSpace.generateFrom (Set.range Set.Iio) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio A)
  have hs' : MeasurableSet[MeasurableSpace.generateFrom (Set.range Set.Iio)] s := hm ▸ hs
  refine nullMeasurable_generateFrom (s := Set.range Set.Iio) ?_ hs'
  rintro _ ⟨a, rfl⟩
  exact hf.nullMeasurableSet_lt μ a

/-- Every lower semianalytic function from a Hausdorff space into a second-countable linear order
equipped with the order topology and Borel $\sigma$-algebra is almost-everywhere measurable for
every $s$-finite measure on a $\sigma$-algebra containing the open sets. -/
theorem LowerSemiAnalytic.aemeasurable {X A : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LinearOrder A] [TopologicalSpace A]
    [SecondCountableTopology A] [OrderTopology A] [MeasurableSpace A] [BorelSpace A]
    {f : X → A} (hf : LowerSemiAnalytic f) (μ : Measure X) [SFinite μ] :
    AEMeasurable f μ :=
  (hf.nullMeasurable μ).aemeasurable

end Core

section Closure

/-- Precomposing a lower semianalytic function on a Hausdorff space with a continuous map from a
Polish space yields a lower semianalytic function. -/
theorem LowerSemiAnalytic.comp_continuous {Z X A : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [TopologicalSpace X] [T2Space X] [Preorder A] {f : X → A} (hf : LowerSemiAnalytic f)
    {g : Z → X} (hg : Continuous g) :
    LowerSemiAnalytic (f ∘ g) :=
  fun a ↦ (hf a).preimage hg

/-- Precomposing a lower semianalytic function between Polish Borel spaces with a Borel measurable
map yields a lower semianalytic function. -/
theorem LowerSemiAnalytic.comp_measurable {X Y A : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Preorder A] {f : Y → A} (hf : LowerSemiAnalytic f) {g : X → Y}
    (hg : Measurable g) :
    LowerSemiAnalytic (f ∘ g) := by
  intro a
  have heq : {x : X | (f ∘ g) x < a} =
      Prod.fst '' ((Set.univ ×ˢ {y : Y | f y < a}) ∩ {p : X × Y | g p.1 = p.2}) := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, Function.comp_apply, Prod.exists]
    exact ⟨fun hx ↦ ⟨x, g x, ⟨hx, rfl⟩, rfl⟩, fun ⟨x', y, ⟨hy, hxy⟩, hx'⟩ ↦ by
      subst hx'; rw [hxy]; exact hy⟩
  rw [heq]
  have hprod : AnalyticSet (Set.univ ×ˢ {y : Y | f y < a} : Set (X × Y)) :=
    isClosed_univ.analyticSet.prod (hf a)
  have hgraph : MeasurableSet {p : X × Y | g p.1 = p.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd
  exact (hprod.inter_measurableSet hgraph).image_fst

/-- The pointwise sum of two $[0, \infty]$-valued lower semianalytic functions on a Hausdorff space
is lower semianalytic. -/
theorem LowerSemiAnalytic.add {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : X → ℝ≥0∞} (hf : LowerSemiAnalytic f) (hg : LowerSemiAnalytic g) :
    LowerSemiAnalytic fun x ↦ f x + g x := by
  intro a
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using analyticSet_empty
  rcases eq_or_ne a ⊤ with rfl | hat
  · have heq : {x : X | f x + g x < ⊤} = {x : X | f x < ⊤} ∩ {x : X | g x < ⊤} := by
      ext x
      exact ENNReal.add_lt_top
    rw [heq]
    exact (hf ⊤).inter (hg ⊤)
  · lift a to ℝ≥0 using hat
    let I : Set (ℚ × ℚ) :=
      {pq | 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ (Real.toNNReal pq.1 : ℝ≥0∞) + Real.toNNReal pq.2 ≤ a}
    have heq : {x : X | f x + g x < (a : ℝ≥0∞)} =
        ⋃ pq : I, {x : X | f x < Real.toNNReal pq.val.1} ∩ {x : X | g x < Real.toNNReal pq.val.2}
          := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.exists]
      refine ⟨fun hx ↦ ?_, fun ⟨⟨p, q⟩, ⟨_, _, hpq⟩, hfx, hgx⟩ ↦ ?_⟩
      · have hfx_top : f x ≠ ⊤ := fun h ↦ by simp [h] at hx
        have hgx_top : g x ≠ ⊤ := fun h ↦ by simp [h] at hx
        lift f x to ℝ≥0 using hfx_top with u
        lift g x to ℝ≥0 using hgx_top with v
        rw [← ENNReal.coe_add, ENNReal.coe_lt_coe] at hx
        set δ : ℝ≥0 := (a - (u + v)) / 2
        have hδ : 0 < δ := half_pos (tsub_pos_iff_lt.mpr hx)
        obtain ⟨p, hp0, hup, hpu⟩ := (NNReal.lt_iff_exists_rat_btwn u (u + δ)).1
          (lt_add_of_pos_right u hδ)
        obtain ⟨q, hq0, hvq, hqv⟩ := (NNReal.lt_iff_exists_rat_btwn v (v + δ)).1
          (lt_add_of_pos_right v hδ)
        refine ⟨(p, q), ⟨hp0, hq0, ?_⟩, ENNReal.coe_lt_coe.2 hup, ENNReal.coe_lt_coe.2 hvq⟩
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
        calc
          Real.toNNReal p + Real.toNNReal q ≤ (u + δ) + (v + δ) := add_le_add hpu.le hqv.le
          _ = u + v + (δ + δ) := by ring
          _ = u + v + (a - (u + v)) := by rw [add_halves]
          _ = a := add_tsub_cancel_of_le hx.le
      · exact (ENNReal.add_lt_add hfx hgx).trans_le hpq
    rw [heq]
    exact AnalyticSet.iUnion fun pq ↦ (hf _).inter (hg _)

/-- Multiplying a $[0, \infty]$-valued lower semianalytic function by a nonzero finite constant
yields a lower semianalytic function. -/
theorem LowerSemiAnalytic.const_mul {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (hf : LowerSemiAnalytic f) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    LowerSemiAnalytic fun x ↦ c * f x := by
  intro a
  have heq : {x : X | c * f x < a} = {x : X | f x < a / c} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc)]
  rw [heq]
  exact hf (a / c)

/-- Multiplying any $[0, \infty]$-valued function on a Polish space by $0$ yields a lower
semianalytic function. -/
lemma lowerSemiAnalytic_zero_mul {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ≥0∞) : LowerSemiAnalytic fun x ↦ (0 : ℝ≥0∞) * f x := by
  simpa only [zero_mul] using lowerSemiAnalytic_const (X := X) (0 : ℝ≥0∞)

/-- Taking the pointwise infimum over the second coordinate of a lower semianalytic function on a
product space into a complete linear order yields a lower semianalytic function on the first
factor. -/
theorem LowerSemiAnalytic.iInf_fst {X U A : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [CompleteLinearOrder A] {c : X × U → A} (hc : LowerSemiAnalytic c) :
    LowerSemiAnalytic fun x ↦ ⨅ u, c (x, u) := by
  intro a
  have heq : {x : X | (⨅ u, c (x, u)) < a} = Prod.fst '' {p : X × U | c p < a} := by
    ext x
    simp [iInf_lt_iff]
  rw [heq]
  exact (hc a).image_fst

/-- Taking the pointwise infimum over the first coordinate of a lower semianalytic function on a
product space into a complete linear order yields a lower semianalytic function on the second
factor. -/
theorem LowerSemiAnalytic.iInf_snd {U X A : Type*} [TopologicalSpace U] [TopologicalSpace X]
    [CompleteLinearOrder A] {c : U × X → A} (hc : LowerSemiAnalytic c) :
    LowerSemiAnalytic fun x ↦ ⨅ u, c (u, x) := by
  intro a
  have heq : {x : X | (⨅ u, c (u, x)) < a} = Prod.snd '' {p : U × X | c p < a} := by
    ext x
    simp [iInf_lt_iff]
  rw [heq]
  exact (hc a).image_snd

/-- The pointwise infimum of a countable family of lower semianalytic functions into a complete
linear order is lower semianalytic. -/
theorem LowerSemiAnalytic.iInf {X A : Type*} {ι : Sort*} [TopologicalSpace X]
    [CompleteLinearOrder A] [Countable ι] {f : ι → X → A} (hf : ∀ i, LowerSemiAnalytic (f i)) :
    LowerSemiAnalytic fun x ↦ ⨅ i, f i x := by
  intro a
  have heq : {x : X | (⨅ i, f i x) < a} = ⋃ i : PLift ι, {x : X | f i.down x < a} := by
    ext x
    simp [iInf_lt_iff]
  rw [heq]
  exact AnalyticSet.iUnion fun i ↦ hf i.down a

end Closure

section Selection

/-- **Bertsekas–Shreve $\varepsilon$-optimal measurable selection theorem.** Given a lower
semianalytic cost function $c : X \times U \to [0, \infty]$ on the product of a metrizable space
$X$ (whose $\sigma$-algebra contains the open sets) and a nonempty countably generated Borel
topological space $U$, any $s$-finite measure $\mu$ on $X$, and any $\varepsilon > 0$, there exists
a measurable selector $u : X \to U$ such that $c(x, u(x)) \le \inf_{v \in U} c(x, v) + \varepsilon$
for $\mu$-almost every $x \in X$. -/
theorem LowerSemiAnalytic.exists_measurable_ae_le_iInf_add
    {X U : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace.CountablyGenerated U] [Nonempty U]
    {c : X × U → ℝ≥0∞} (hc : LowerSemiAnalytic c)
    (μ : Measure X) [SFinite μ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ u : X → U, Measurable u ∧ ∀ᵐ x ∂μ, c (x, u x) ≤ (⨅ v, c (x, v)) + ε := by
  classical
  -- Step 1: Discretize `ε` into thresholds `a k = (k + 1) * δ`, measurable cores `B k`, and
  -- Jankov–von Neumann almost-everywhere uniformizing selectors `uSeq k`.
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.mpr hε)
  have hδ_pos : (0 : ℝ≥0) < δ := ENNReal.coe_pos.1 hδ0
  let a : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) * δ
  let R : ℕ → Set (X × U) := fun k ↦ {p : X × U | c p < a k}
  let E : ℕ → Set X := fun k ↦ Prod.fst '' R k
  have hE_eq : ∀ k x, x ∈ E k ↔ (⨅ v, c (x, v)) < a k := by
    intro k x
    simp [E, R, iInf_lt_iff]
  have hE_null : ∀ k, NullMeasurableSet (E k) μ := fun k ↦ (hc (a k)).image_fst.nullMeasurableSet μ
  choose B _ hB_meas hB_ae using fun k ↦ (hE_null k).exists_measurable_subset_ae_eq
  choose uSeq huSeq_meas huSeq_ae using fun k ↦
    (hc (a k)).exists_measurable_ae_uniformization μ
  -- Step 2: Patch `uSeq` along `D k = disjointed B k` and prove measurability.
  let D : ℕ → Set X := disjointed B
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hB_meas
  let u : X → U :=
    fun x ↦ if hx : ∃ k, x ∈ B k then uSeq (Nat.find hx) x else Classical.arbitrary U
  refine ⟨u, fun S hS ↦ ?_, ?_⟩
  · have hpre : u ⁻¹' S =
        (⋃ k, D k ∩ uSeq k ⁻¹' S) ∪ ((⋃ k, B k)ᶜ ∩ {_x | Classical.arbitrary U ∈ S}) := by
      ext x
      by_cases hx : ∃ k, x ∈ B k
      · have hx_union : x ∈ ⋃ k, B k := Set.mem_iUnion.2 hx
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_compl_iff, hx_union, not_true_eq_false, false_and, or_false, u, hx, ↓reduceDIte]
        refine ⟨fun h ↦ ⟨Nat.find hx, ?_, h⟩, fun ⟨k, hkD, hku⟩ ↦ ?_⟩
        · change x ∈ disjointed B (Nat.find hx)
          rw [disjointed_eq_inter_compl]
          exact ⟨Nat.find_spec hx, Set.mem_iInter₂.2 fun j hj ↦ Nat.find_min hx hj⟩
        · have hk_eq : Nat.find hx = k := by
            rw [Nat.find_eq_iff]
            change x ∈ disjointed B k at hkD
            rw [disjointed_eq_inter_compl] at hkD
            exact ⟨hkD.1, fun j hj ↦ Set.mem_iInter₂.1 hkD.2 j hj⟩
          rwa [hk_eq]
      · have hnotB : ∀ k, x ∉ B k := fun k hk ↦ hx ⟨k, hk⟩
        have hnotD : ∀ k, x ∉ D k := fun k hk ↦ hx ⟨k, disjointed_subset B k hk⟩
        simp [u, hnotB, hnotD]
    rw [hpre]
    exact (MeasurableSet.iUnion fun k ↦ (hD_meas k).inter (huSeq_meas k hS)).union
      ((MeasurableSet.iUnion hB_meas).compl.inter (MeasurableSet.const _))
  -- Step 3: Verify `c (x, u x) ≤ ⨅ v, c (x, v) + ε` outside the countable union of null sets.
  · have hae : ∀ᵐ x ∂μ, (∀ k, x ∈ B k ↔ x ∈ E k) ∧ (∀ k, x ∈ E k → c (x, uSeq k x) < a k) := by
      rw [Filter.eventually_and]
      exact ⟨ae_all_iff.2 hB_ae, ae_all_iff.2 huSeq_ae⟩
    filter_upwards [hae] with x ⟨hxBE, hxu⟩
    rcases eq_or_ne (⨅ v, c (x, v)) ⊤ with htop | hntop
    · simp [htop]
    · set y : ℝ≥0 := (⨅ v, c (x, v)).toNNReal
      have hy : (y : ℝ≥0∞) = ⨅ v, c (x, v) := ENNReal.coe_toNNReal hntop
      obtain ⟨n, hn⟩ := exists_nat_gt (y / δ)
      have hyn : (⨅ v, c (x, v)) < a n := by
        rw [div_lt_iff₀ hδ_pos] at hn
        have hn_succ : y < ((n + 1 : ℕ) : ℝ≥0) * δ :=
          hn.trans (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self n)) hδ_pos)
        rw [← hy]
        calc
          (y : ℝ≥0∞) < ((((n + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hn_succ
          _ = a n := by simp [a]
      have hx_ex : ∃ k, x ∈ B k := ⟨n, (hxBE n).2 ((hE_eq n x).2 hyn)⟩
      have hux : u x = uSeq (Nat.find hx_ex) x := by simp [u, hx_ex]
      have hk₀E : x ∈ E (Nat.find hx_ex) := (hxBE _).1 (Nat.find_spec hx_ex)
      have hc_lt : c (x, u x) < a (Nat.find hx_ex) := by
        rw [hux]
        exact hxu _ hk₀E
      cases hk₀ : Nat.find hx_ex with
      | zero =>
        rw [hk₀] at hc_lt
        have ha0 : a 0 ≤ ε := by
          simpa [a] using hδε.le
        exact hc_lt.le.trans (ha0.trans le_add_self)
      | succ m =>
        rw [hk₀] at hc_lt
        have hm_notB : x ∉ B m := Nat.find_min hx_ex (hk₀ ▸ Nat.lt_succ_self m)
        have hm_notE : x ∉ E m := fun h ↦ hm_notB ((hxBE m).2 h)
        have ham_le : a m ≤ ⨅ v, c (x, v) := by
          rwa [hE_eq, not_lt] at hm_notE
        have ha_succ : a (m + 1) = a m + δ := by
          simp [a, Nat.cast_add, add_mul]
        calc
          c (x, u x) ≤ a (m + 1) := hc_lt.le
          _ = a m + δ := ha_succ
          _ ≤ (⨅ v, c (x, v)) + ε := add_le_add ham_le hδε.le

end Selection

section Witnesses

/-- The map $x \mapsto \max(x, 0)$ (cast to $[0, \infty]$ via `ENNReal.ofReal`) is lower
semianalytic on $\mathbb{R}$. -/
lemma lowerSemiAnalytic_ennrealOfReal : LowerSemiAnalytic fun x : ℝ ↦ ENNReal.ofReal x :=
  ENNReal.continuous_ofReal.lowerSemiAnalytic

/-- The indicator of $(0, \infty)$ on $\mathbb{R}$ taking values in $[0, \infty]$ is lower
semianalytic. -/
lemma lowerSemiAnalytic_ite_Iic_zero :
    LowerSemiAnalytic fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ≥0∞) else 1 := by
  have hm : Measurable fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ≥0∞) else 1 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact hm.lowerSemiAnalytic

/-- The indicator of $(0, \infty)$ on $\mathbb{R}$ taking values in $[0, \infty]$ is not
continuous. -/
theorem not_continuous_ite_Iic_zero :
    ¬ Continuous fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ≥0∞) else 1 := by
  intro hc
  have hne_open : ¬ IsOpen (Set.Iic (0 : ℝ)) := fun ho ↦ by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho (0 : ℝ) (by simp)
    have hpos : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
      simp [Metric.mem_ball, abs_of_pos (lt_min (half_pos hε) one_pos),
        (min_le_left _ _).trans_lt (half_lt_self hε)]
    have hle : min (ε / 2) 1 ≤ 0 := hsub hpos
    linarith [lt_min (half_pos hε) one_pos]
  have heq : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ≥0∞) else 1) ⁻¹' Set.Iio 1 = Set.Iic (0 : ℝ) := by
    ext x
    by_cases hx : x ≤ 0 <;> simp [hx]
  exact hne_open (heq ▸ isOpen_Iio.preimage hc)

private noncomputable def ratRange : AddSubgroup ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.range

private noncomputable def vitaliSet : Set ℝ :=
  Set.range fun c : Quotient (QuotientAddGroup.leftRel ratRange) ↦ Int.fract (Quotient.out c)

private lemma vitaliSet_subset_Ico : vitaliSet ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x ⟨c, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma infinite_rat_Icc : Infinite (Set.Icc (-1 : ℚ) 1) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨1 / ((n : ℚ) + 1),
      le_trans (by norm_num) (by positivity : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1)),
      div_le_one_of_le₀ (by norm_num) (by positivity)⟩) ?_
  intro m n hmn
  have hval : ((m : ℚ) + 1)⁻¹ = ((n : ℚ) + 1)⁻¹ := by
    simpa only [one_div] using congrArg Subtype.val hmn
  have hq : (m : ℚ) = (n : ℚ) := by
    have := inv_inj.1 hval
    linarith
  exact Nat.cast_injective hq

private lemma vitaliSet_translate_disjoint :
    Pairwise fun q₁ q₂ : ℚ ↦
      Disjoint ((fun x : ℝ ↦ -(q₁ : ℝ) + x) ⁻¹' vitaliSet)
        ((fun x : ℝ ↦ -(q₂ : ℝ) + x) ⁻¹' vitaliSet) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  have hq_diff : Quotient.out c₁ - Quotient.out c₂ ∈ ratRange := by
    have h1 : (Quotient.out c₁ - Int.fract (Quotient.out c₁)) -
        (Quotient.out c₂ - Int.fract (Quotient.out c₂)) +
        ((q₂ : ℝ) - (q₁ : ℝ)) = Quotient.out c₁ - Quotient.out c₂ := by
      dsimp only [Set.mem_preimage] at hc₁ hc₂
      linarith
    rw [← h1]
    have hf1 : Quotient.out c₁ - Int.fract (Quotient.out c₁) = (⌊Quotient.out c₁⌋ : ℝ) := by
      linarith [Int.fract_add_floor (Quotient.out c₁)]
    have hf2 : Quotient.out c₂ - Int.fract (Quotient.out c₂) = (⌊Quotient.out c₂⌋ : ℝ) := by
      linarith [Int.fract_add_floor (Quotient.out c₂)]
    rw [hf1, hf2]
    refine ⟨(⌊Quotient.out c₁⌋ : ℚ) - (⌊Quotient.out c₂⌋ : ℚ) + (q₂ - q₁), ?_⟩
    change (((⌊Quotient.out c₁⌋ : ℚ) - (⌊Quotient.out c₂⌋ : ℚ) + (q₂ - q₁) : ℚ) : ℝ) = _
    push_cast
    ring
  have hrel : QuotientAddGroup.leftRel ratRange (Quotient.out c₁) (Quotient.out c₂) := by
    rw [QuotientAddGroup.leftRel_apply]
    simpa [sub_eq_add_neg, add_comm] using ratRange.neg_mem hq_diff
  have hc_eq : c₁ = c₂ := by
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound hrel
  have hx_eq : -(q₁ : ℝ) + x = -(q₂ : ℝ) + x := by
    dsimp only [Set.mem_preimage] at hc₁ hc₂
    rw [← hc₁, ← hc₂, hc_eq]
  exact hne (Rat.cast_injective (by linarith : (q₁ : ℝ) = q₂))

private lemma Ico_subset_iUnion_vitaliSet_translate :
    Set.Ico (0 : ℝ) 1 ⊆
      ⋃ q : Set.Icc (-1 : ℚ) 1, (fun x : ℝ ↦ -((q : ℚ) : ℝ) + x) ⁻¹' vitaliSet := by
  intro x hx
  let c : Quotient (QuotientAddGroup.leftRel ratRange) :=
    Quotient.mk (QuotientAddGroup.leftRel ratRange) x
  have hrel : QuotientAddGroup.leftRel ratRange (Quotient.out c) x :=
    Quotient.exact (Quotient.out_eq c)
  rw [QuotientAddGroup.leftRel_apply] at hrel
  obtain ⟨r, hr⟩ := hrel
  have hr' : (r : ℝ) = -Quotient.out c + x := hr
  let q : ℚ := r + ⌊Quotient.out c⌋
  have hqx : -((q : ℚ) : ℝ) + x = Int.fract (Quotient.out c) := by
    have hfloor := Int.fract_add_floor (Quotient.out c)
    simp only [q, Rat.cast_add, Rat.cast_intCast]
    linarith
  have hq_mem : q ∈ Set.Icc (-1 : ℚ) 1 := by
    have hv_in : Int.fract (Quotient.out c) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hqR : (-1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 :=
      ⟨by linarith [hx.1, hx.2, hv_in.1, hv_in.2, hqx],
        by linarith [hx.1, hx.2, hv_in.1, hv_in.2, hqx]⟩
    exact ⟨by exact_mod_cast hqR.1, by exact_mod_cast hqR.2⟩
  exact Set.mem_iUnion.2 ⟨⟨q, hq_mem⟩, ⟨c, hqx.symm⟩⟩

private lemma iUnion_vitaliSet_translate_subset_Icc :
    (⋃ q : Set.Icc (-1 : ℚ) 1, (fun x : ℝ ↦ -((q : ℚ) : ℝ) + x) ⁻¹' vitaliSet) ⊆
      Set.Icc (-1 : ℝ) 2 := by
  intro x hx
  obtain ⟨⟨q, hq⟩, hc⟩ := Set.mem_iUnion.1 hx
  have hv_in : -((q : ℚ) : ℝ) + x ∈ Set.Ico (0 : ℝ) 1 := vitaliSet_subset_Ico hc
  have hq1 : (-1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have hq2 : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  exact ⟨by linarith [hv_in.1, hq1], by linarith [hv_in.2, hq2]⟩

private lemma not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hv
  let S : Set ℚ := Set.Icc (-1 : ℚ) 1
  let T : S → Set ℝ := fun q ↦ (fun x : ℝ ↦ -((q : ℚ) : ℝ) + x) ⁻¹' vitaliSet
  have : Infinite S := infinite_rat_Icc
  have hT_null : ∀ q : S, NullMeasurableSet (T q) volume := fun q ↦
    hv.preimage (measurePreserving_add_left volume (-((q : ℚ) : ℝ))).quasiMeasurePreserving
  have hT_vol : ∀ q : S, volume (T q) = volume vitaliSet := fun q ↦
    measure_preimage_add volume (-((q : ℚ) : ℝ)) vitaliSet
  have hT_disj : Pairwise fun q₁ q₂ ↦ Disjoint (T q₁) (T q₂) := fun _ _ hne ↦
    vitaliSet_translate_disjoint (Subtype.coe_ne_coe.mpr hne)
  by_cases hv0 : volume vitaliSet = 0
  · have h1 : (1 : ℝ≥0∞) ≤ volume (⋃ q : S, T q) := by
      calc
        (1 : ℝ≥0∞) = volume (Set.Ico (0 : ℝ) 1) := by simp [Real.volume_Ico]
        _ ≤ volume (⋃ q : S, T q) := measure_mono Ico_subset_iUnion_vitaliSet_translate
    have h0 : volume (⋃ q : S, T q) ≤ 0 := by
      calc
        volume (⋃ q : S, T q) ≤ ∑' q : S, volume (T q) := measure_iUnion_le T
        _ = ∑' _ : S, (0 : ℝ≥0∞) := tsum_congr fun q ↦ by rw [hT_vol q, hv0]
        _ = 0 := by simp
    exact absurd (h1.trans h0) (by norm_num)
  · have htop : volume (⋃ q : S, T q) = ⊤ := by
      rw [measure_iUnion₀ (hT_disj.mono fun _ _ h ↦ h.aedisjoint) hT_null]
      simpa [hT_vol] using ENNReal.tsum_const_eq_top_of_ne_zero (α := S) hv0
    have hle : volume (⋃ q : S, T q) ≤ 3 := by
      have h3 : volume (Set.Icc (-1 : ℝ) 2) = 3 := by
        rw [Real.volume_Icc]
        norm_num
      exact h3 ▸ measure_mono iUnion_vitaliSet_translate_subset_Icc
    rw [htop] at hle
    exact absurd hle (by simp)

/-- There exists a function $f : \mathbb{R} \to [0, \infty]$ that is not lower semianalytic. -/
theorem exists_not_lowerSemiAnalytic_real :
    ∃ f : ℝ → ℝ≥0∞, ¬ LowerSemiAnalytic f := by
  classical
  refine ⟨fun x ↦ if x ∈ vitaliSet then 0 else 1, fun hf ↦ ?_⟩
  have hsub : {x : ℝ | (if x ∈ vitaliSet then (0 : ℝ≥0∞) else 1) < 1} = vitaliSet := by
    ext x
    by_cases hx : x ∈ vitaliSet <;> simp [hx]
  have han : AnalyticSet vitaliSet := hsub ▸ hf 1
  exact not_nullMeasurableSet_vitaliSet (han.nullMeasurableSet volume)

end Witnesses

end

end

end MeasureTheory
