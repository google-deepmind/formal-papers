module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Bases

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Kuratowski and Istrăţescu Measures of Noncompactness, Ball Addition, and Minimal Sets

This module is the canonical home of the extended and real-valued Kuratowski measures of
noncompactness (`Metric.eKuratowskiMeasure` and `Metric.kuratowskiMeasure`), develops their
metric, Lipschitz/isometry, and Darbo–Sadovskii normed-space calculus (including Darbo's
convex-hull invariance), develops the Istrăţescu separation measure of noncompactness `β(Q)`
(`Metric.istratescuNoncompactness`), compares `χ(Q)`, `β(Q)`, and `α(Q)` via
`χ(Q) ≤ β(Q) ≤ α(Q) ≤ 2 χ(Q)`, proves the infinite-dimensional ball-addition identity
`χ(Q + t • closedBall 0 1) = χ(Q) + t`, and establishes the axiomatic theory of measures of
noncompactness and `φ`-minimal sets (`Metric.IsMinimalFor`, `Metric.IsMinimalizable`,
`Metric.IsStrictlyMinimalizable`, and Benavides's minimalizability theorems for `β` and `χ`).

## Main declarations

* `Metric.eKuratowskiMeasure`, `Metric.kuratowskiMeasure`: extended (`ℝ≥0∞`) and real (`ℝ`)
  Kuratowski measures of noncompactness via `Metric.HasDiamCover`, with boundedness, diameter,
  monotonicity, closure, binary union, total-boundedness, relative-compactness, Lipschitz, isometry,
  Minkowski sum, translation, scaling, and Darbo convex-hull invariance.
* `Metric.IsInfinitelySeparated`, `Metric.istratescuNoncompactness`: infinite `r`-separated
  sequences, Istrăţescu separation measure `β(Q)`, and its bounded-set calculus.
* `Metric.kuratowskiMeasure_le_of_hasDiamCover`,
  `Metric.exists_hasDiamCover_of_kuratowskiMeasure_lt`,
  `Metric.hausdorffNoncompactness_le_istratescuNoncompactness`,
  `Metric.istratescuNoncompactness_le_kuratowskiMeasure`,
  `Metric.kuratowskiMeasure_le_two_mul_hausdorff`,
  `Metric.hausdorffNoncompactness_add_closedBall`: diameter-cover interface, comparison chain
  `χ ≤ β ≤ α ≤ 2 χ`, and infinite-dimensional ball addition.
* `Metric.IsTopologicalMNC`, `Metric.IsUnionMaxMNC`, `Metric.IsMinimalFor`,
  `Metric.IsMinimalizable`, `Metric.IsStrictlyMinimalizable`,
  `Metric.exists_isMinimalFor_of_union_eq`, `Metric.exists_isMinimalFor_kuratowskiMeasure`,
  `Metric.isMinimalFor_istratescu_of_kuratowskiMeasure`,
  `Metric.isMinimalizable_istratescuNoncompactness`,
  `Metric.isStrictlyMinimalizable_hausdorffNoncompactness`: axiomatic MNCs and minimal sets.

## References

* Amra Rekić-Vuković, Nermin Okičić, *Another look at the continuity of moduli of noncompact
  convexity*, arXiv:2111.12407 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Metric

open Set Bornology Filter TopologicalSpace
open scoped NNReal ENNReal Pointwise

section MetricCalculus
variable {E : Type*} [PseudoMetricSpace E]

/-- The extended Kuratowski measure of noncompactness of `B ⊆ E` in `ℝ≥0∞`, defined as the infimum
of `r : ℝ≥0` such that `B` admits a finite diameter-`r` covering (`Metric.HasDiamCover`). -/
@[expose]
noncomputable def eKuratowskiMeasure (B : Set E) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : ∃ n : ℕ, Metric.HasDiamCover (r : ℝ) B n), (r : ℝ≥0∞)

lemma eKuratowskiMeasure_def (B : Set E) :
    eKuratowskiMeasure B =
      ⨅ (r : ℝ≥0) (_ : ∃ n : ℕ, Metric.HasDiamCover (r : ℝ) B n), (r : ℝ≥0∞) := rfl

/-- The real-valued Kuratowski measure of noncompactness of `B ⊆ E`, defined as
`(eKuratowskiMeasure B).toReal` (guarded against `⊤ ↦ 0` truncation by `Bornology.IsBounded B`). -/
@[expose]
noncomputable def kuratowskiMeasure (B : Set E) : ℝ := (eKuratowskiMeasure B).toReal

lemma kuratowskiMeasure_def (B : Set E) : kuratowskiMeasure B = (eKuratowskiMeasure B).toReal := rfl

/-- `Metric.kuratowskiMeasure` is always nonnegative. -/
lemma kuratowskiMeasure_nonneg (B : Set E) : 0 ≤ kuratowskiMeasure B := ENNReal.toReal_nonneg

lemma eKuratowskiMeasure_le_of_hasDiamCover {B : Set E} {r : ℝ≥0} {n : ℕ}
    (h : HasDiamCover (r : ℝ) B n) : eKuratowskiMeasure B ≤ (r : ℝ≥0∞) := iInf₂_le r ⟨n, h⟩

private lemma eKuratowskiMeasure_le_ofReal_of_hasDiamCover {B : Set E} {r : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (h : HasDiamCover r B n) : eKuratowskiMeasure B ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_eq_coe_nnreal hr ▸ eKuratowskiMeasure_le_of_hasDiamCover (r := ⟨r, hr⟩) h

private lemma exists_hasDiamCover_of_eKuratowskiMeasure_lt {B : Set E} {r : ℝ≥0}
    (h : eKuratowskiMeasure B < (r : ℝ≥0∞)) : ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  rcases iInf_lt_iff.mp h with ⟨s, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨⟨n, hn⟩, hs_lt⟩
  exact ⟨n, hn.mono_scale (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs_lt).le)⟩

private lemma exists_hasDiamCover_add_pos {B : Set E} (hB : eKuratowskiMeasure B ≠ ⊤)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) = eKuratowskiMeasure B + δ ∧ ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  let r : ℝ≥0 := (eKuratowskiMeasure B).toNNReal + δ
  have hr_eq : (r : ℝ≥0∞) = eKuratowskiMeasure B + δ := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hB]
  exact ⟨r, hr_eq, exists_hasDiamCover_of_eKuratowskiMeasure_lt
    (hr_eq ▸ ENNReal.lt_add_right hB (ENNReal.coe_ne_zero.mpr hδ.ne'))⟩

private lemma eKuratowskiMeasure_le_iff {B : Set E} {a : ℝ≥0∞} :
    eKuratowskiMeasure B ≤ a ↔ ∀ r : ℝ≥0, a < (r : ℝ≥0∞) → ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  refine ⟨fun h r har ↦ exists_hasDiamCover_of_eKuratowskiMeasure_lt (h.trans_lt har), fun h ↦ ?_⟩
  rcases eq_or_ne a ⊤ with rfl | ha_top; · exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hr_eq : ((a.toNNReal + ε : ℝ≥0) : ℝ≥0∞) = a + ε := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal ha_top]
  rcases h (a.toNNReal + ε)
    (hr_eq ▸ ENNReal.lt_add_right ha_top (ENNReal.coe_ne_zero.mpr hε.ne')) with ⟨_, hn⟩
  exact (eKuratowskiMeasure_le_of_hasDiamCover hn).trans_eq hr_eq

/-- The empty set has extended Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_empty : eKuratowskiMeasure (∅ : Set E) = 0 :=
  le_antisymm
    (by simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_empty 0)) zero_le

/-- The empty set has real Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiMeasure_empty : kuratowskiMeasure (∅ : Set E) = 0 := by
  simp [kuratowskiMeasure_def]

/-- Every singleton `{x}` has extended Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_singleton (x : E) : eKuratowskiMeasure ({x} : Set E) = 0 :=
  le_antisymm (by simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_iff.mpr
    ⟨fun _ : Fin 1 ↦ {x}, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩,
      fun _ ↦ ⟨isBounded_singleton, by simp⟩⟩)) zero_le

/-- Every singleton `{x}` has real Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiMeasure_singleton (x : E) : kuratowskiMeasure ({x} : Set E) = 0 := by
  simp [kuratowskiMeasure_def]

/-- Closure invariance `eKuratowskiMeasure (closure B) = eKuratowskiMeasure B`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_closure (B : Set E) :
    eKuratowskiMeasure (closure B) = eKuratowskiMeasure B := by
  simp only [eKuratowskiMeasure_def, hasDiamCover_closure_iff]

/-- Closure invariance `kuratowskiMeasure (closure B) = kuratowskiMeasure B`. -/
@[simp, grind =]
theorem kuratowskiMeasure_closure (B : Set E) :
    kuratowskiMeasure (closure B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]

private lemma eKuratowskiMeasure_le_ofReal_diam {B : Set E} (hB : IsBounded B) :
    eKuratowskiMeasure B ≤ ENNReal.ofReal (Metric.diam B) :=
  eKuratowskiMeasure_le_ofReal_of_hasDiamCover diam_nonneg
    (hasDiamCover_iff.mpr ⟨fun _ : Fin 1 ↦ B, fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ ⟨hB, le_rfl⟩⟩)

/-- `Metric.eKuratowskiMeasure B` is strictly less than `⊤` if and only if `B` is bounded. -/
theorem eKuratowskiMeasure_lt_top_iff_isBounded {B : Set E} :
    eKuratowskiMeasure B < ⊤ ↔ IsBounded B := by
  refine ⟨fun h ↦ ?_,
    fun hB ↦ (eKuratowskiMeasure_le_ofReal_diam hB).trans_lt ENNReal.ofReal_lt_top⟩
  rcases iInf_lt_iff.mp h with ⟨_, hr⟩
  rcases iInf_lt_iff.mp hr with ⟨⟨_, hn⟩, _⟩
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  exact (isBounded_iUnion.mpr fun i ↦ (hd i).1).subset hU

private lemma eKuratowskiMeasure_ne_top_of_isBounded {B : Set E} (hB : IsBounded B) :
    eKuratowskiMeasure B ≠ ⊤ := (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB).ne

/-- Coercing `kuratowskiMeasure B` to `ℝ≥0∞` recovers `eKuratowskiMeasure B` when `B` is bounded. -/
theorem ofReal_kuratowskiMeasure {B : Set E} (hB : IsBounded B) :
    ENNReal.ofReal (kuratowskiMeasure B) = eKuratowskiMeasure B :=
  ENNReal.ofReal_toReal (eKuratowskiMeasure_ne_top_of_isBounded hB)

/-- Unconditional extended diameter upper bound `eKuratowskiMeasure B ≤ Metric.ediam B`. -/
theorem eKuratowskiMeasure_le_ediam (B : Set E) : eKuratowskiMeasure B ≤ Metric.ediam B := by
  rcases eq_or_ne (Metric.ediam B) ⊤ with htop | hfin
  · exact htop ▸ le_top
  · exact (eKuratowskiMeasure_le_ofReal_diam (isBounded_iff_ediam_ne_top.mpr hfin)).trans_eq
      (ENNReal.ofReal_toReal hfin)

/-- Unconditional real diameter upper bound `kuratowskiMeasure B ≤ Metric.diam B`. -/
theorem kuratowskiMeasure_le_diam (B : Set E) : kuratowskiMeasure B ≤ Metric.diam B := by
  by_cases hB : IsBounded B
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eKuratowskiMeasure_le_ofReal_diam hB)).trans_eq (ENNReal.toReal_ofReal diam_nonneg)
  · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hB)
    simpa [kuratowskiMeasure_def, htop] using diam_nonneg

/-- Closed-ball upper bound `kuratowskiMeasure (closedBall x r) ≤ 2 * r` for `r ≥ 0`. -/
theorem kuratowskiMeasure_closedBall_le {x : E} {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiMeasure (Metric.closedBall x r) ≤ 2 * r :=
  (kuratowskiMeasure_le_diam _).trans (diam_closedBall hr)

/-- Subset monotonicity of `Metric.eKuratowskiMeasure`. -/
theorem eKuratowskiMeasure_mono {A B : Set E} (hAB : A ⊆ B) :
    eKuratowskiMeasure A ≤ eKuratowskiMeasure B :=
  le_iInf₂ fun _ ⟨_, hn⟩ ↦ eKuratowskiMeasure_le_of_hasDiamCover (hn.mono_set hAB)

/-- Subset monotonicity of `Metric.kuratowskiMeasure` when the ambient set `B₂` is bounded. -/
theorem kuratowskiMeasure_mono {A B₂ : Set E} (hAB : A ⊆ B₂) (hB₂ : IsBounded B₂) :
    kuratowskiMeasure A ≤ kuratowskiMeasure B₂ :=
  ENNReal.toReal_mono (eKuratowskiMeasure_ne_top_of_isBounded hB₂) (eKuratowskiMeasure_mono hAB)

/-- Binary-union maximum law for `Metric.eKuratowskiMeasure`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_union (A B : Set E) :
    eKuratowskiMeasure (A ∪ B) = max (eKuratowskiMeasure A) (eKuratowskiMeasure B) := by
  refine le_antisymm (eKuratowskiMeasure_le_iff.mpr fun r hr ↦ ?_)
    (max_le (eKuratowskiMeasure_mono subset_union_left)
      (eKuratowskiMeasure_mono subset_union_right))
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt ((le_max_left _ _).trans_lt hr) with ⟨m, hm⟩
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt ((le_max_right _ _).trans_lt hr) with ⟨n, hn⟩
  rcases hasDiamCover_iff.mp hm with ⟨U, hU, hdU⟩
  rcases hasDiamCover_iff.mp hn with ⟨V, hV, hdV⟩
  refine ⟨m + n, hasDiamCover_iff.mpr ⟨Fin.addCases U V, fun x hx ↦ ?_, fun k ↦ ?_⟩⟩
  · rcases hx with hxA | hxB
    · rcases mem_iUnion.mp (hU hxA) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Fin.castAdd n i, by simpa using hi⟩
    · rcases mem_iUnion.mp (hV hxB) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨Fin.natAdd m j, by simpa using hj⟩
  · exact Fin.addCases (motive := fun k ↦
        IsBounded (Fin.addCases U V k) ∧ Metric.diam (Fin.addCases U V k) ≤ r)
      (fun i ↦ by simpa using hdU i) (fun j ↦ by simpa using hdV j) k

/-- Binary-union maximum law for `Metric.kuratowskiMeasure` on bounded sets `A` and `B`. -/
theorem kuratowskiMeasure_union {A B : Set E} (hA : IsBounded A) (hB : IsBounded B) :
    kuratowskiMeasure (A ∪ B) = max (kuratowskiMeasure A) (kuratowskiMeasure B) := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_union, ENNReal.toReal_max
    (eKuratowskiMeasure_ne_top_of_isBounded hA) (eKuratowskiMeasure_ne_top_of_isBounded hB)]
  rfl

private lemma eKuratowskiMeasure_iUnion_le {ι : Type*} [Finite ι] (U : ι → Set E) :
    eKuratowskiMeasure (⋃ i, U i) ≤ ⨆ i, eKuratowskiMeasure (U i) := by
  cases nonempty_fintype ι; classical
  rw [show (⋃ i, U i) = ⋃ i ∈ (Finset.univ : Finset ι), U i by simp]
  refine Finset.induction_on Finset.univ (by simp) fun a _ _ ih ↦ ?_
  rw [Finset.set_biUnion_insert, eKuratowskiMeasure_union]
  exact max_le (le_iSup (fun i ↦ eKuratowskiMeasure (U i)) a) ih

/-- Every finite subset `B ⊆ E` has `Metric.eKuratowskiMeasure B = 0`. -/
theorem _root_.Set.Finite.eKuratowskiMeasure_eq_zero {B : Set E} (hB : B.Finite) :
    eKuratowskiMeasure B = 0 := by
  rcases hB.exists_finset_coe with ⟨s, rfl⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simpa [← singleton_union] using ih

/-- Every finite subset `B ⊆ E` has `Metric.kuratowskiMeasure B = 0`. -/
theorem _root_.Set.Finite.kuratowskiMeasure_eq_zero {B : Set E} (hB : B.Finite) :
    kuratowskiMeasure B = 0 := by
  rw [kuratowskiMeasure_def, hB.eKuratowskiMeasure_eq_zero, ENNReal.toReal_zero]

/-- `Metric.eKuratowskiMeasure B = 0` if and only if `B` is totally bounded. -/
theorem eKuratowskiMeasure_eq_zero_iff {B : Set E} :
    eKuratowskiMeasure B = 0 ↔ TotallyBounded B := by
  refine ⟨fun h0 ↦ ?_, fun htb ↦ le_antisymm (eKuratowskiMeasure_le_iff.mpr fun r hr ↦
    ⟨_, hasDiamCover_diamCoveringNumber_of_totallyBounded htb
      (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr))⟩) zero_le⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne; · exact totallyBounded_empty
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  rw [ENNReal.ofReal_eq_coe_nnreal (half_pos hε).le] at hpos
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt (h0 ▸ hpos) with ⟨n, hn⟩
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  have hex : ∀ i : Fin n, ∃ c : E, U i ⊆ ball c ε := fun i ↦ by
    rcases (U i).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · exact ⟨hB_ne.some, by simp [hemp]⟩
    · exact ⟨x, fun y hy ↦ mem_ball.mpr
        ((dist_le_diam_of_mem (hd i).1 hy hx).trans_lt ((hd i).2.trans_lt (half_lt_self hε)))⟩
  choose c hc using hex
  exact ⟨range c, finite_range c, hU.trans (iUnion_subset fun i _ hy ↦
    mem_iUnion₂.mpr ⟨c i, mem_range_self i, hc i hy⟩)⟩

/-- For a bounded set `B ⊆ E`, `kuratowskiMeasure B = 0` if and only if `B` is totally bounded. -/
theorem kuratowskiMeasure_eq_zero_iff_of_isBounded {B : Set E} (hB : IsBounded B) :
    kuratowskiMeasure B = 0 ↔ TotallyBounded B := by
  rw [← eKuratowskiMeasure_eq_zero_iff, ← ofReal_kuratowskiMeasure hB, ENNReal.ofReal_eq_zero]
  exact (kuratowskiMeasure_nonneg B).ge_iff_eq'.symm
end MetricCalculus

section CompleteMetricCalculus
variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

/-- In a complete pseudometric space `E`, `eKuratowskiMeasure B = 0` if and only if `closure B` is
compact. -/
theorem eKuratowskiMeasure_eq_zero_iff_isCompact_closure {B : Set E} :
    eKuratowskiMeasure B = 0 ↔ IsCompact (closure B) := by
  rw [eKuratowskiMeasure_eq_zero_iff, isCompact_iff_totallyBounded_isComplete,
    totallyBounded_closure]
  exact ⟨fun h ↦ ⟨h, isClosed_closure.isComplete⟩, And.left⟩

/-- In a complete pseudometric space `E`, a bounded set `B` satisfies `kuratowskiMeasure B = 0` if
and only if `closure B` is compact. -/
theorem kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded {B : Set E}
    (hB : IsBounded B) : kuratowskiMeasure B = 0 ↔ IsCompact (closure B) := by
  rw [kuratowskiMeasure_eq_zero_iff_of_isBounded hB, ← eKuratowskiMeasure_eq_zero_iff,
    eKuratowskiMeasure_eq_zero_iff_isCompact_closure]
end CompleteMetricCalculus

section LipschitzDistortion
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Lipschitz distortion of `Metric.eKuratowskiMeasure`: if `f : E → F` is `K`-Lipschitz, then
`eKuratowskiMeasure (f '' B) ≤ K * eKuratowskiMeasure B`. -/
theorem _root_.LipschitzWith.eKuratowskiMeasure_image_le {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (B : Set E) :
    eKuratowskiMeasure (f '' B) ≤ (K : ℝ≥0∞) * eKuratowskiMeasure B := by
  rcases eq_zero_or_pos K with rfl | hK_pos
  · simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
    have h0 : ∀ a ∈ f '' B, ∀ b ∈ f '' B, dist a b ≤ 0 := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; simpa using hf.dist_le_mul x y
    simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_iff.mpr
      ⟨fun _ : Fin 1 ↦ f '' B, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩,
        fun _ ↦ ⟨isBounded_iff.mpr ⟨0, h0⟩, diam_le_of_forall_dist_le le_rfl h0⟩⟩)
  · rcases eq_or_ne (eKuratowskiMeasure B) ⊤ with htop | hfin
    · simp [htop, ENNReal.coe_ne_zero.mpr hK_pos.ne']
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rcases exists_hasDiamCover_add_pos hfin (div_pos hε hK_pos) with ⟨r, hr_eq, n, hn⟩
      rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
      have hcov : HasDiamCover (((K * r : ℝ≥0) : ℝ)) (f '' B) n := by
        refine hasDiamCover_iff.mpr ⟨fun i ↦ f '' U i, ?_, fun i ↦ ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          rcases mem_iUnion.mp (hU hx) with ⟨i, hxi⟩; exact mem_iUnion.mpr ⟨i, ⟨x, hxi, rfl⟩⟩
        · have hdist : ∀ a ∈ f '' U i, ∀ b ∈ f '' U i, dist a b ≤ (K : ℝ) * r := by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
            exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left
              ((dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2) K.coe_nonneg)
          exact ⟨isBounded_iff.mpr ⟨(K : ℝ) * r, hdist⟩,
            diam_le_of_forall_dist_le (mul_nonneg K.coe_nonneg r.coe_nonneg) hdist⟩
      calc eKuratowskiMeasure (f '' B)
        _ ≤ ((K * r : ℝ≥0) : ℝ≥0∞) := eKuratowskiMeasure_le_of_hasDiamCover hcov
        _ = (K : ℝ≥0∞) * eKuratowskiMeasure B + ε := by
            rw [ENNReal.coe_mul, hr_eq, mul_add, ← ENNReal.coe_mul, mul_div_cancel₀ _ hK_pos.ne']

/-- Real Lipschitz distortion of `Metric.kuratowskiMeasure` on bounded sets `B ⊆ E`. -/
theorem _root_.LipschitzWith.kuratowskiMeasure_image_le {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) {B : Set E} (hB : IsBounded B) :
    kuratowskiMeasure (f '' B) ≤ (K : ℝ) * kuratowskiMeasure B := by
  have hne := ENNReal.mul_ne_top (a := (K : ℝ≥0∞)) ENNReal.coe_ne_top
    (eKuratowskiMeasure_ne_top_of_isBounded hB)
  exact (ENNReal.toReal_mono hne (hf.eKuratowskiMeasure_image_le B)).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, kuratowskiMeasure_def])

/-- Isometries preserve `Metric.eKuratowskiMeasure`. -/
theorem _root_.Isometry.eKuratowskiMeasure_image {f : E → F} (hf : Isometry f) (B : Set E) :
    eKuratowskiMeasure (f '' B) = eKuratowskiMeasure B := by
  refine le_antisymm (by simpa using hf.lipschitzWith.eKuratowskiMeasure_image_le B)
    (le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_)
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  refine eKuratowskiMeasure_le_of_hasDiamCover (hasDiamCover_iff.mpr
    ⟨fun i ↦ f ⁻¹' U i, fun x hx ↦ ?_, fun i ↦ ?_⟩)
  · rcases mem_iUnion.mp (hU (mem_image_of_mem f hx)) with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
  · have hdist : ∀ x ∈ f ⁻¹' U i, ∀ y ∈ f ⁻¹' U i, dist x y ≤ (r : ℝ) := fun x hx y hy ↦ by
      rw [← hf.dist_eq x y]
      exact (dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2
    exact ⟨isBounded_iff.mpr ⟨(r : ℝ), hdist⟩, diam_le_of_forall_dist_le r.coe_nonneg hdist⟩

/-- Isometries preserve `Metric.kuratowskiMeasure`. -/
theorem _root_.Isometry.kuratowskiMeasure_image {f : E → F} (hf : Isometry f) (B : Set E) :
    kuratowskiMeasure (f '' B) = kuratowskiMeasure B := by
  simp [kuratowskiMeasure_def, hf.eKuratowskiMeasure_image B]

/-- Isometric equivalences preserve `Metric.kuratowskiMeasure`. -/
theorem _root_.IsometryEquiv.kuratowskiMeasure_image (e : E ≃ᵢ F) (B : Set E) :
    kuratowskiMeasure (e '' B) = kuratowskiMeasure B :=
  e.isometry.kuratowskiMeasure_image B
end LipschitzDistortion

section SeminormedAddCommGroup
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Minkowski subadditivity
`eKuratowskiMeasure (A + B) ≤ eKuratowskiMeasure A + eKuratowskiMeasure B` in any seminormed
additive commutative group. -/
theorem eKuratowskiMeasure_add_le (A B : Set E) :
    eKuratowskiMeasure (A + B) ≤ eKuratowskiMeasure A + eKuratowskiMeasure B := by
  rcases eq_or_ne (eKuratowskiMeasure A) ⊤ with hA | hA; · simp [hA]
  rcases eq_or_ne (eKuratowskiMeasure B) ⊤ with hB | hB; · simp [hB]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rcases exists_hasDiamCover_add_pos hA (half_pos hε) with ⟨rA, hrA_eq, m, hm⟩
  rcases exists_hasDiamCover_add_pos hB (half_pos hε) with ⟨rB, hrB_eq, n, hn⟩
  rcases hasDiamCover_iff.mp hm with ⟨U, hU, hdU⟩
  rcases hasDiamCover_iff.mp hn with ⟨V, hV, hdV⟩
  have hcov : HasDiamCover (((rA + rB : ℝ≥0) : ℝ)) (A + B) (m * n) := by
    refine hasDiamCover_iff.mpr
      ⟨fun p ↦ U (finProdFinEquiv.symm p).1 + V (finProdFinEquiv.symm p).2, ?_, fun p ↦ ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases mem_iUnion.mp (hU ha) with ⟨i, hi⟩
      rcases mem_iUnion.mp (hV hb) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using Set.add_mem_add hi hj⟩
    · let ij := finProdFinEquiv.symm p
      have hdist : ∀ x ∈ U ij.1 + V ij.2, ∀ y ∈ U ij.1 + V ij.2, dist x y ≤ (rA + rB : ℝ≥0) := by
        rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩; push_cast
        exact (dist_add_add_le u₁ v₁ u₂ v₂).trans
          (add_le_add ((dist_le_diam_of_mem (hdU ij.1).1 hu₁ hu₂).trans (hdU ij.1).2)
            ((dist_le_diam_of_mem (hdV ij.2).1 hv₁ hv₂).trans (hdV ij.2).2))
      exact ⟨isBounded_iff.mpr ⟨_, hdist⟩, diam_le_of_forall_dist_le (NNReal.coe_nonneg _) hdist⟩
  calc eKuratowskiMeasure (A + B)
    _ ≤ ((rA + rB : ℝ≥0) : ℝ≥0∞) := eKuratowskiMeasure_le_of_hasDiamCover hcov
    _ = eKuratowskiMeasure A + eKuratowskiMeasure B + ε := by
        rw [ENNReal.coe_add, hrA_eq, hrB_eq, add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- Real Minkowski subadditivity of `Metric.kuratowskiMeasure` on bounded sets `A, B ⊆ E`. -/
theorem kuratowskiMeasure_add_le {A B : Set E} (hA : IsBounded A) (hB : IsBounded B) :
    kuratowskiMeasure (A + B) ≤ kuratowskiMeasure A + kuratowskiMeasure B :=
  ENNReal.toReal_le_add (eKuratowskiMeasure_add_le A B)
    (eKuratowskiMeasure_ne_top_of_isBounded hA) (eKuratowskiMeasure_ne_top_of_isBounded hB)

/-- Translation invariance `eKuratowskiMeasure (v +ᵥ B) = eKuratowskiMeasure B`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_vadd (v : E) (B : Set E) :
    eKuratowskiMeasure (v +ᵥ B) = eKuratowskiMeasure B := by
  have hle : ∀ w : E, ∀ S : Set E, eKuratowskiMeasure (w +ᵥ S) ≤ eKuratowskiMeasure S :=
    fun w S ↦ by
      have hlip : LipschitzWith 1 (fun x : E ↦ w +ᵥ x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_add_left]
      rw [← Set.image_vadd]; simpa using hlip.eKuratowskiMeasure_image_le S
  exact le_antisymm (hle v B) (by simpa [neg_vadd_vadd] using hle (-v) (v +ᵥ B))

/-- Real translation invariance `kuratowskiMeasure (v +ᵥ B) = kuratowskiMeasure B`. -/
@[simp, grind =]
theorem kuratowskiMeasure_vadd (v : E) (B : Set E) :
    kuratowskiMeasure (v +ᵥ B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]
end SeminormedAddCommGroup

section SeminormedSpace
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar homogeneity `eKuratowskiMeasure (c • B) = ENNReal.ofReal |c| * eKuratowskiMeasure B`
for every `c : ℝ` and `B ⊆ E`. -/
theorem eKuratowskiMeasure_smul (c : ℝ) (B : Set E) :
    eKuratowskiMeasure (c • B) = ENNReal.ofReal |c| * eKuratowskiMeasure B := by
  have hlip : ∀ s : ℝ, ∀ S : Set E,
      eKuratowskiMeasure (s • S) ≤ ENNReal.ofReal |s| * eKuratowskiMeasure S := fun s S ↦ by
    have hs_lip : LipschitzWith |s|.toNNReal (fun x : E ↦ s • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal _ (abs_nonneg s), dist_eq_norm, dist_eq_norm, ← smul_sub,
          norm_smul, Real.norm_eq_abs]
    rw [← Set.image_smul]; exact hs_lip.eKuratowskiMeasure_image_le S
  refine le_antisymm (hlip c B) ?_
  rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ENNReal.ofReal |c| * eKuratowskiMeasure B
    _ = ENNReal.ofReal |c| * eKuratowskiMeasure (c⁻¹ • (c • B)) := by rw [inv_smul_smul₀ hc B]
    _ ≤ ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| * eKuratowskiMeasure (c • B)) :=
        mul_le_mul_of_nonneg_left (hlip c⁻¹ (c • B)) zero_le
    _ = eKuratowskiMeasure (c • B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv,
          mul_inv_cancel₀ (abs_pos.mpr hc).ne', ENNReal.ofReal_one, one_mul]

/-- Real scalar homogeneity `kuratowskiMeasure (c • B) = |c| * kuratowskiMeasure B`. -/
theorem kuratowskiMeasure_smul (c : ℝ) (B : Set E) :
    kuratowskiMeasure (c • B) = |c| * kuratowskiMeasure B := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← kuratowskiMeasure_def]

private lemma eKuratowskiMeasure_convexJoin_le (A B : Set E) :
    eKuratowskiMeasure (convexJoin ℝ A B) ≤ max (eKuratowskiMeasure A) (eKuratowskiMeasure B) := by
  rcases A.eq_empty_or_nonempty with rfl | _; · simp
  rcases B.eq_empty_or_nonempty with rfl | _; · simp
  by_cases hA_bdd : IsBounded A
  · by_cases hB_bdd : IsBounded B
    · rcases (hA_bdd.union hB_bdd).subset_closedBall 0 with ⟨R, hR⟩
      let M : ℝ := max R 1
      have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right R 1)
      have hnorm : ∀ z ∈ A ∪ B, ‖z‖ ≤ M := fun z hz ↦
        (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 1)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let denom : ℝ≥0 := ⟨4 * M, (mul_pos four_pos hM_pos).le⟩
      have hden_pos : 0 < denom := NNReal.coe_pos.mp (mul_pos four_pos hM_pos)
      let δ : ℝ≥0 := ε / denom
      rcases exists_finite_isCover_of_totallyBounded (div_pos hε hden_pos).ne'
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded with ⟨T, hT_sub, hTf, hT_cov⟩
      have : Finite T := hTf
      let W : T → Set E := fun t ↦
        (t.val • A + (1 - t.val) • B) + closedBall (0 : E) (2 * M * (δ : ℝ))
      have hcov : convexJoin ℝ A B ⊆ ⋃ t, W t := fun x hx ↦ by
        rcases mem_convexJoin.mp hx with ⟨a, ha, b, hb, u, v, hu, _, huv, rfl⟩
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        rcases mem_iUnion₂.mp (hT_cov.subset_iUnion_closedBall ⟨hu, by linarith⟩) with ⟨t, htT, hut⟩
        refine mem_iUnion.mpr ⟨⟨t, htT⟩, ?_⟩
        rw [show u • a + (1 - u) • b = (t • a + (1 - t) • b) + (u - t) • (a - b) by module]
        refine Set.add_mem_add
          (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)) ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have hut_le : |u - t| ≤ (δ : ℝ) := by simpa [Real.dist_eq, δ] using mem_closedBall.mp hut
        have haM := hnorm a (subset_union_left ha); have hbM := hnorm b (subset_union_right hb)
        have hab_norm : ‖a - b‖ ≤ 2 * M := (norm_sub_le a b).trans (by linarith)
        exact (mul_le_mul hut_le hab_norm (norm_nonneg _) δ.coe_nonneg).trans_eq (mul_comm _ _)
      refine (eKuratowskiMeasure_mono hcov).trans
        ((eKuratowskiMeasure_iUnion_le W).trans (iSup_le fun t ↦ ?_))
      rcases hT_sub t.property with ⟨ht0, ht1⟩
      have ht1' : 0 ≤ 1 - t.val := sub_nonneg.mpr ht1
      let μ := max (eKuratowskiMeasure A) (eKuratowskiMeasure B)
      calc eKuratowskiMeasure (W t)
        _ ≤ (eKuratowskiMeasure (t.val • A) + eKuratowskiMeasure ((1 - t.val) • B)) +
              ENNReal.ofReal (4 * M * (δ : ℝ)) :=
            (eKuratowskiMeasure_add_le _ _).trans (add_le_add (eKuratowskiMeasure_add_le _ _)
              ((eKuratowskiMeasure_le_ofReal_diam isBounded_closedBall).trans
                (ENNReal.ofReal_le_ofReal ((diam_closedBall (by positivity)).trans_eq (by ring)))))
        _ ≤ (ENNReal.ofReal t.val * μ + ENNReal.ofReal (1 - t.val) * μ) + (ε : ℝ≥0∞) := by
            rw [eKuratowskiMeasure_smul, eKuratowskiMeasure_smul, abs_of_nonneg ht0,
              abs_of_nonneg ht1']
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)) ?_
            have h4Mδ : 4 * M * (δ : ℝ) = (ε : ℝ) := by
              change (denom : ℝ) * ((ε / denom : ℝ≥0) : ℝ) = (ε : ℝ)
              exact_mod_cast mul_div_cancel₀ ε hden_pos.ne'
            rw [h4Mδ, ENNReal.ofReal_coe_nnreal]
        _ = μ + ε := by
            rw [← add_mul, ← ENNReal.ofReal_add ht0 ht1', add_sub_cancel, ENNReal.ofReal_one,
              one_mul]
    · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hB_bdd)
      exact le_top.trans (htop ▸ le_max_right _ _)
  · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hA_bdd)
    exact le_top.trans (htop ▸ le_max_left _ _)

private lemma eKuratowskiMeasure_convexHull_iUnion_le :
    ∀ (n : ℕ) (U : Fin n → Set E),
      eKuratowskiMeasure (convexHull ℝ (⋃ i, U i)) ≤ ⨆ i, eKuratowskiMeasure (convexHull ℝ (U i))
  | 0, _ => by simp
  | n + 1, U => by
      rw [show (⋃ i, U i) = U 0 ∪ ⋃ j : Fin n, U j.succ by ext x; simp [Fin.exists_fin_succ]]
      set B : Set E := ⋃ j : Fin n, U j.succ
      have hB_le : eKuratowskiMeasure (convexHull ℝ B) ≤
          ⨆ i, eKuratowskiMeasure (convexHull ℝ (U i)) :=
        (eKuratowskiMeasure_convexHull_iUnion_le n (fun j ↦ U j.succ)).trans
          (iSup_le fun j ↦ le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) j.succ)
      rcases (U 0).eq_empty_or_nonempty with h0 | h0_ne
      · simpa [h0] using hB_le
      · rcases B.eq_empty_or_nonempty with hB0 | hB_ne
        · rw [hB0, union_empty]; exact le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) 0
        · rw [convexHull_union h0_ne hB_ne]
          exact (eKuratowskiMeasure_convexJoin_le _ _).trans
            (max_le (le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) 0) hB_le)

/-- **Darbo's convex-hull theorem** (extended version): taking the convex hull over `ℝ` in any
seminormed space preserves `Metric.eKuratowskiMeasure`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_convexHull (B : Set E) :
    eKuratowskiMeasure (convexHull ℝ B) = eKuratowskiMeasure B := by
  refine le_antisymm (le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_)
    (eKuratowskiMeasure_mono (subset_convexHull ℝ B))
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hdU⟩
  refine (eKuratowskiMeasure_mono (convexHull_mono hU)).trans
    ((eKuratowskiMeasure_convexHull_iUnion_le n U).trans (iSup_le fun i ↦ ?_))
  exact eKuratowskiMeasure_le_of_hasDiamCover (hasDiamCover_iff.mpr
    ⟨fun _ : Fin 1 ↦ convexHull ℝ (U i), fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ ⟨isBounded_convexHull.mpr (hdU i).1, (convexHull_diam (U i)).trans_le (hdU i).2⟩⟩)

/-- **Darbo's convex-hull theorem** (real version): taking the convex hull over `ℝ` in any
seminormed space preserves `Metric.kuratowskiMeasure`. -/
@[simp, grind =]
theorem kuratowskiMeasure_convexHull (B : Set E) :
    kuratowskiMeasure (convexHull ℝ B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]
end SeminormedSpace

private lemma isBounded_smul_set {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) : IsBounded (c • Q) := by
  have hf : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  simpa only [Set.image_smul] using hf.isBounded_image hQ

private lemma noncompactness_smul_of_le {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (φ : Set E → ℝ)
    (h0 : φ ∅ = 0) (h1 : ∀ x : E, φ {x} = 0)
    (hle : ∀ (a : 𝕜) {A : Set E}, a ≠ 0 → IsBounded A → φ (a • A) ≤ ‖a‖ * φ A)
    (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) : φ (c • Q) = ‖c‖ * φ Q := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | hne
    exacts [by simpa using h0, by rw [Set.zero_smul_set hne]; exact h1 0]
  · refine le_antisymm (hle c hc hQ) ?_
    have hinv := hle c⁻¹ (inv_ne_zero hc) (isBounded_smul_set c hQ)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * φ Q ≤ ‖c‖ * (‖c‖⁻¹ * φ (c • Q)) := mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = φ (c • Q) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

private lemma noncompactness_vadd_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    (φ : Set E → ℝ)
    (hlip : ∀ (f : E → E) {A : Set E}, LipschitzWith 1 f → IsBounded A → φ (f '' A) ≤ φ A)
    (x : E) {Q : Set E} (hQ : IsBounded Q) : φ (x +ᵥ Q) = φ Q := by
  have h1 : LipschitzWith 1 (fun y : E ↦ x +ᵥ y) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_eq_norm]
  have h2 : LipschitzWith 1 (fun y : E ↦ -x +ᵥ y) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_eq_norm]
  refine le_antisymm ((Set.image_vadd (a := x) (t := Q)) ▸ hlip _ h1 hQ) ?_
  have hle := hlip _ h2 (h1.isBounded_image hQ)
  rwa [Set.image_vadd, Set.image_vadd, vadd_vadd, neg_add_cancel, zero_vadd] at hle

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ S := by
  classical
  have : Infinite S := hS.to_subtype; let e := Nat.Subtype.orderIsoOfNat S
  exact ⟨fun n ↦ (e n : ℕ), fun _ _ hmn ↦ e.strictMono hmn, fun n ↦ (e n).property⟩

section KuratowskiCoverInterface

variable {X : Type*} [PseudoMetricSpace X]

/-- If `Q ⊆ X` admits a finite diameter-`r` covering (`r ≥ 0`), then `kuratowskiMeasure Q ≤ r`. -/
theorem kuratowskiMeasure_le_of_hasDiamCover {Q : Set X} {r : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (h : HasDiamCover r Q n) : kuratowskiMeasure Q ≤ r := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hle : eKuratowskiMeasure Q ≤ (r' : ℝ≥0∞) :=
    eKuratowskiMeasure_le_of_hasDiamCover (r := r') h
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq rfl

/-- If `Q ⊆ X` is bounded and `kuratowskiMeasure Q < ε`, then `Q` admits a finite diameter-`ε`
covering. -/
theorem exists_hasDiamCover_of_kuratowskiMeasure_lt {Q : Set X} (hQ : IsBounded Q) {ε : ℝ}
    (hlt : kuratowskiMeasure Q < ε) : ∃ n : ℕ, HasDiamCover ε Q n := by
  have hε0 : 0 < ε := (kuratowskiMeasure_nonneg Q).trans_lt hlt
  let r : ℝ≥0 := ⟨ε, hε0.le⟩
  have hr : (r : ℝ≥0∞) = ENNReal.ofReal ε := (ENNReal.ofReal_eq_coe_nnreal hε0.le).symm
  have helt : eKuratowskiMeasure Q < (r : ℝ≥0∞) := by
    rw [← ofReal_kuratowskiMeasure hQ, hr]
    exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hlt
  rcases iInf_lt_iff.mp helt with ⟨s, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨⟨n, hn⟩, hs_lt⟩
  exact ⟨n, hn.mono_scale (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs_lt).le)⟩

end KuratowskiCoverInterface

section Istratescu

variable {X : Type*} [PseudoMetricSpace X]

/-- `IsInfinitelySeparated r M` holds when `M` contains an injective sequence with pairwise
distances at least `r`. -/
@[expose]
def IsInfinitelySeparated (r : ℝ) (M : Set X) : Prop :=
  ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ∈ M) ∧
    ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m)

/-- Definitional unfolding of `Metric.IsInfinitelySeparated`. -/
lemma isInfinitelySeparated_def {r : ℝ} {M : Set X} :
    IsInfinitelySeparated r M ↔ ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ∈ M) ∧
      ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m) := Iff.rfl

/-- Decreasing the separation threshold preserves `IsInfinitelySeparated`. -/
lemma IsInfinitelySeparated.mono_radius {r₁ r₂ : ℝ} {M : Set X}
    (h : IsInfinitelySeparated r₂ M) (hr : r₁ ≤ r₂) : IsInfinitelySeparated r₁ M :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, fun _ _ hnm ↦ hr.trans (h.choose_spec.2.2 hnm)⟩

/-- Passing to a superset preserves `IsInfinitelySeparated`. -/
lemma IsInfinitelySeparated.mono_set {r : ℝ} {M₁ M₂ : Set X}
    (h : IsInfinitelySeparated r M₁) (hM : M₁ ⊆ M₂) : IsInfinitelySeparated r M₂ :=
  ⟨h.choose, h.choose_spec.1, fun n ↦ hM (h.choose_spec.2.1 n), h.choose_spec.2.2⟩

private lemma isInfinitelySeparated_subseq_of_infinite {r : ℝ} {x : ℕ → X}
    (hx_inj : Function.Injective x) (hx_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m))
    {S : Set ℕ} (hS : S.Infinite) {M : Set X} (hxM : ∀ n ∈ S, x n ∈ M) :
    IsInfinitelySeparated r M := by
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hS
  exact ⟨x ∘ φ, hx_inj.comp hφ_mono.injective, fun k ↦ hxM _ (hφ_mem k),
    fun _ _ hkl ↦ hx_sep (hφ_mono.injective.ne hkl)⟩

/-- The Istrăţescu separation measure of noncompactness `β(Q)` of `Q` (`0` if unbounded). -/
@[expose]
noncomputable def istratescuNoncompactness (Q : Set X) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q})

/-- Definitional unfolding of `Metric.istratescuNoncompactness`. -/
lemma istratescuNoncompactness_def (Q : Set X) :
    istratescuNoncompactness Q = sSup (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q}) := rfl

/-- The Istrăţescu measure of noncompactness is nonnegative. -/
theorem istratescuNoncompactness_nonneg (Q : Set X) : 0 ≤ istratescuNoncompactness Q :=
  Real.sSup_nonneg (by rintro r (rfl | ⟨hr, -⟩); exacts [le_rfl, hr.le])

private lemma bddAbove_setOf_isInfinitelySeparated {Q : Set X} (hQ : IsBounded Q) :
    BddAbove (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q}) :=
  ⟨diam Q, by rintro r (rfl | ⟨-, x, -, hx_mem, hx_sep⟩); exacts
    [diam_nonneg, (hx_sep zero_ne_one).trans (dist_le_diam_of_mem hQ (hx_mem 0) (hx_mem 1))]⟩

/-- If `Q` is bounded and infinitely `r`-separated, then `r ≤ β(Q)`. -/
theorem le_istratescuNoncompactness_of_isInfinitelySeparated {Q : Set X} (hQ : IsBounded Q)
    {r : ℝ} (h : IsInfinitelySeparated r Q) : r ≤ istratescuNoncompactness Q := by
  rcases le_or_gt r 0 with hr | hr
  exacts [hr.trans (istratescuNoncompactness_nonneg Q),
    le_csSup (bddAbove_setOf_isInfinitelySeparated hQ) (Or.inr ⟨hr, h⟩)]

/-- If `0 ≤ r < β(Q)`, then there exists `s > r` such that `Q` is infinitely `s`-separated. -/
theorem exists_isInfinitelySeparated_of_lt_istratescuNoncompactness {Q : Set X} {r : ℝ}
    (hr : 0 ≤ r) (hlt : r < istratescuNoncompactness Q) :
    ∃ s : ℝ, r < s ∧ IsInfinitelySeparated s Q := by
  let S : Set ℝ := insert 0 {s : ℝ | 0 < s ∧ IsInfinitelySeparated s Q}
  have hS_pos : 0 < sSup S := hr.trans_lt hlt
  have hS_bdd : BddAbove S := by
    by_contra hnb; rw [Real.sSup_of_not_bddAbove hnb] at hS_pos; exact lt_irrefl 0 hS_pos
  obtain ⟨s, hsS, hrs⟩ := (lt_csSup_iff hS_bdd ⟨0, mem_insert 0 _⟩).mp hlt
  rcases hsS with rfl | ⟨-, hs_sep⟩
  exacts [False.elim (lt_irrefl 0 (hr.trans_lt hrs)), ⟨s, hrs, hs_sep⟩]

/-- The empty set has Istrăţescu measure of noncompactness `0`. -/
@[simp, grind =]
theorem istratescuNoncompactness_empty : istratescuNoncompactness (∅ : Set X) = 0 := by
  have hempty : {r : ℝ | 0 < r ∧ IsInfinitelySeparated r (∅ : Set X)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨x, -, hx, -⟩; exact hx 0
  rw [istratescuNoncompactness_def, hempty, insert_empty_eq, csSup_singleton]

/-- Every singleton has Istrăţescu measure of noncompactness `0`. -/
@[simp, grind =]
theorem istratescuNoncompactness_singleton (x : X) :
    istratescuNoncompactness ({x} : Set X) = 0 := by
  have hempty : {r : ℝ | 0 < r ∧ IsInfinitelySeparated r ({x} : Set X)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨y, hy_inj, hy_mem, -⟩
    exact zero_ne_one (hy_inj ((mem_singleton_iff.mp (hy_mem 0)).trans
      (mem_singleton_iff.mp (hy_mem 1)).symm))
  rw [istratescuNoncompactness_def, hempty, insert_empty_eq, csSup_singleton]

private lemma exists_isInfinitelySeparated_of_not_hasFiniteEpsNet {ε : ℝ} (hε : 0 < ε)
    {Q : Set X} (hnet : ¬ HasFiniteEpsNet ε Q) : IsInfinitelySeparated ε Q := by
  classical
  let P (n : ℕ) (f : Fin n → X) : Prop :=
    (∀ i, f i ∈ Q) ∧ ∀ i j : Fin n, i < j → ε ≤ dist (f i) (f j)
  have hstep : ∀ n (f : Fin n → X), P n f → ∃ y : X, P (n + 1) (Fin.snoc f y) := by
    intro n f ⟨hf_mem, hf_sep⟩
    have hnot : ¬ IsEpsNet ε Q (range f) := fun h ↦ hnet ⟨range f, finite_range f, h⟩
    rw [isEpsNet_def] at hnot; push Not at hnot; obtain ⟨y, hyQ, hy_sep⟩ := hnot
    refine ⟨y, Fin.lastCases (by simpa using hyQ) (fun i ↦ by simpa using hf_mem i),
      Fin.lastCases (fun j hij ↦ absurd hij (Fin.not_lt.mpr (Fin.le_last j)))
        (fun i j hij ↦ Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij)⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_last, dist_comm]; exact hy_sep (f i) (mem_range_self i)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf_sep i j' (Fin.castSucc_lt_castSucc_iff.mp hij')
  let seq : (n : ℕ) → Subtype (P n) := Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    fun n s ↦ ⟨Fin.snoc s.val (hstep n s.val s.property).choose,
        (hstep n s.val s.property).choose_spec⟩
  let x : ℕ → X := fun n ↦ (seq (n + 1)).val (Fin.last n)
  have hval : ∀ n m (hm : m < n), (seq n).val ⟨m, hm⟩ = x m := fun n ↦ by
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = Fin.castSucc ⟨m, hmn⟩ := rfl
        have hsucc : (seq (n + 1)).val =
            Fin.snoc (seq n).val (hstep n (seq n).val (seq n).property).choose := rfl
        rw [hcast, hsucc, Fin.snoc_castSucc]; exact ih m hmn
      · rfl
  have hx_ne : ∀ ⦃n m : ℕ⦄, n ≠ m → ε ≤ dist (x n) (x m) := by
    have hlt : ∀ m n : ℕ, m < n → ε ≤ dist (x m) (x n) := fun m n hmn ↦
      (hval (n + 1) m (Nat.lt_succ_of_lt hmn)) ▸
        (seq (n + 1)).property.2 ⟨m, Nat.lt_succ_of_lt hmn⟩ ⟨n, Nat.lt_succ_self n⟩ hmn
    intro n m hnm; rcases lt_trichotomy n m with h | rfl | h
    exacts [hlt n m h, False.elim (hnm rfl), by rw [dist_comm]; exact hlt m n h]
  refine ⟨x, fun n m heq ↦ ?_, fun n ↦ (seq (n + 1)).property.1 (Fin.last n), hx_ne⟩
  by_contra hne; have hle := hx_ne hne; rw [heq, dist_self] at hle; linarith

/-- Monotonicity of the Istrăţescu measure of noncompactness on bounded sets. -/
theorem istratescuNoncompactness_mono {Q₁ Q₂ : Set X} (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsBounded Q₂) :
    istratescuNoncompactness Q₁ ≤ istratescuNoncompactness Q₂ := by
  refine csSup_le_csSup (bddAbove_setOf_isInfinitelySeparated hQ₂) ⟨0, mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨hr_pos, hr_sep⟩); exacts [mem_insert 0 _, Or.inr ⟨hr_pos, hr_sep.mono_set hsub⟩]

/-- Closure invariance of the Istrăţescu measure of noncompactness for bounded sets. -/
theorem istratescuNoncompactness_closure {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness (closure Q) = istratescuNoncompactness Q := by
  classical
  refine le_antisymm ?_ (istratescuNoncompactness_mono subset_closure hQ.closure)
  refine le_of_not_gt fun hlt ↦ ?_; set r := istratescuNoncompactness Q
  obtain ⟨s, hrs, x, _, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (istratescuNoncompactness_nonneg Q) hlt
  have hδ : 0 < (s - r) / 4 := by linarith
  let y : ℕ → X := fun n ↦ (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose
  have hy_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → (r + s) / 2 ≤ dist (y n) (y m) := fun n m hnm ↦ by
    have h2 := (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose_spec.2
    have h3 := (Metric.mem_closure_iff.mp (hx_mem m) ((s - r) / 4) hδ).choose_spec.2
    rw [dist_comm] at h3; linarith [dist_triangle4 (x n) (y n) (y m) (x m), hx_sep hnm]
  have hs'_pos : 0 < (r + s) / 2 := by have := istratescuNoncompactness_nonneg Q; linarith
  linarith [le_istratescuNoncompactness_of_isInfinitelySeparated hQ ⟨y,
    fun n m heq ↦ by by_contra hnm; have := hy_sep hnm; rw [heq, dist_self] at this; linarith,
    fun n ↦ (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose_spec.1, hy_sep⟩]

/-- Finite union property: `β(Q₁ ∪ Q₂) = max (β(Q₁)) (β(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem istratescuNoncompactness_union {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    istratescuNoncompactness (Q₁ ∪ Q₂) =
      max (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂) := by
  refine le_antisymm ?_ (max_le
    (istratescuNoncompactness_mono subset_union_left (hQ₁.union hQ₂))
    (istratescuNoncompactness_mono subset_union_right (hQ₁.union hQ₂)))
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hms, x, hx_inj, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      ((istratescuNoncompactness_nonneg Q₁).trans (le_max_left _ _)) hlt
  have huniv : (univ : Set ℕ) ⊆ {n | x n ∈ Q₁} ∪ {n | x n ∈ Q₂} := fun n _ ↦ hx_mem n
  rcases Set.infinite_union.mp (infinite_univ.mono huniv) with hS | hS
  · have := le_istratescuNoncompactness_of_isInfinitelySeparated hQ₁
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hS fun _ hn ↦ hn)
    linarith [le_max_left (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂)]
  · have := le_istratescuNoncompactness_of_isInfinitelySeparated hQ₂
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hS fun _ hn ↦ hn)
    linarith [le_max_right (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂)]

/-- Lipschitz distortion bound: if `f : X → Y` is `K`-Lipschitz and `Q` is bounded, then
`β(f '' Q) ≤ K * β(Q)`. -/
theorem istratescuNoncompactness_image_le_of_lipschitz {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness (f '' Q) ≤ (K : ℝ) * istratescuNoncompactness Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hs_gt, y, hy_inj, hy_mem, hy_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (mul_nonneg K.coe_nonneg (istratescuNoncompactness_nonneg Q)) hlt
  rcases eq_zero_or_pos K with rfl | hK_pos
  · have hs_pos : 0 < s := by simpa using hs_gt
    obtain ⟨x₀, _, hx₀⟩ := hy_mem 0; obtain ⟨x₁, _, hx₁⟩ := hy_mem 1
    have h0 : dist (y 0) (y 1) ≤ 0 := by simpa [← hx₀, ← hx₁] using hf.dist_le_mul x₀ x₁
    linarith [hy_sep zero_ne_one]
  · have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    have hK_pos' : 0 < s / (K : ℝ) := div_pos (lt_of_le_of_lt
      (mul_nonneg hK_real.le (istratescuNoncompactness_nonneg Q)) hs_gt) hK_real
    let x : ℕ → X := fun n ↦ (hy_mem n).choose
    have hx_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → s / (K : ℝ) ≤ dist (x n) (x m) := fun n m hnm ↦
      (div_le_iff₀' hK_real).mpr ((hy_sep hnm).trans (by
        simpa only [x, (hy_mem n).choose_spec.2, (hy_mem m).choose_spec.2] using
          hf.dist_le_mul (x n) (x m)))
    have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hQ ⟨x, fun n m heq ↦ by
      by_contra hnm; have := hx_sep hnm; rw [heq, dist_self] at this; linarith,
      fun n ↦ (hy_mem n).choose_spec.1, hx_sep⟩
    have hmul : s ≤ (K : ℝ) * istratescuNoncompactness Q := by
      calc s = (K : ℝ) * (s / K) := (mul_div_cancel₀ s hK_real.ne').symm
        _ ≤ (K : ℝ) * istratescuNoncompactness Q := mul_le_mul_of_nonneg_left hle hK_real.le
    linarith

section IstratescuNormSMul

/-- Translation invariance of the Istrăţescu measure of noncompactness. -/
theorem istratescuNoncompactness_vadd {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {Q : Set E} (hQ : IsBounded Q) :
    istratescuNoncompactness (x +ᵥ Q) = istratescuNoncompactness Q :=
  noncompactness_vadd_of_lipschitz istratescuNoncompactness
    (fun _ {_} hf hA ↦ by simpa using istratescuNoncompactness_image_le_of_lipschitz hf hA) x hQ

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- Positive homogeneity of `β(Q)` under scalar multiplication of bounded sets. -/
theorem istratescuNoncompactness_smul (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) :
    istratescuNoncompactness (c • Q) = ‖c‖ * istratescuNoncompactness Q := by
  refine noncompactness_smul_of_le istratescuNoncompactness istratescuNoncompactness_empty
    istratescuNoncompactness_singleton (fun a A _ hA ↦ ?_) c hQ
  have hf : LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  simpa only [Set.image_smul, coe_nnNorm] using istratescuNoncompactness_image_le_of_lipschitz hf hA

end IstratescuNormSMul

end Istratescu

section ComparisonAndBallAddition

variable {X : Type*} [PseudoMetricSpace X]

/-- Comparison between Hausdorff and Istrăţescu measures: `χ(Q) ≤ β(Q)` for bounded `Q`. -/
theorem hausdorffNoncompactness_le_istratescuNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness Q ≤ istratescuNoncompactness Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  set r := istratescuNoncompactness Q; set ε := (r + hausdorffNoncompactness Q) / 2
  have hε_pos : 0 < ε := by have := istratescuNoncompactness_nonneg Q; dsimp only [ε]; linarith
  have hnot : ¬ HasFiniteEpsNet ε Q := fun hnet ↦
    not_lt.mpr (hausdorffNoncompactness_le_of_hasFiniteEpsNet hε_pos hnet)
      (by dsimp only [ε]; linarith)
  have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hQ
    (exists_isInfinitelySeparated_of_not_hasFiniteEpsNet hε_pos hnot)
  dsimp only [ε] at hle; linarith

/-- Comparison between Istrăţescu and Kuratowski measures: `β(Q) ≤ α(Q)` for bounded `Q`. -/
theorem istratescuNoncompactness_le_kuratowskiMeasure {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness Q ≤ kuratowskiMeasure Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hks, x, _, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (kuratowskiMeasure_nonneg Q) hlt
  set r := (kuratowskiMeasure Q + s) / 2
  have hkr : kuratowskiMeasure Q < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r]; linarith
  obtain ⟨m, U, hU_cov, hU_diam⟩ := exists_hasDiamCover_of_kuratowskiMeasure_lt hQ hkr
  let g : ℕ → Fin m := fun n ↦ (mem_iUnion.mp (hU_cov (hx_mem n))).choose
  obtain ⟨n, k, hnk, hgnk⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hnU : x n ∈ U (g k) := hgnk ▸ (mem_iUnion.mp (hU_cov (hx_mem n))).choose_spec
  have hkU : x k ∈ U (g k) := (mem_iUnion.mp (hU_cov (hx_mem k))).choose_spec
  linarith [hx_sep hnk, dist_le_diam_of_mem (hU_diam (g k)).1 hnU hkU, (hU_diam (g k)).2]

/-- Comparison between Kuratowski and Hausdorff measures: `α(Q) ≤ 2 χ(Q)` for bounded `Q`. -/
theorem kuratowskiMeasure_le_two_mul_hausdorff {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiMeasure Q ≤ 2 * hausdorffNoncompactness Q := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := hausdorffNoncompactness Q + δ / 2
  have hε_pos : 0 < ε :=
    add_pos_of_nonneg_of_pos (hausdorffNoncompactness_nonneg Q) (half_pos hδ)
  obtain ⟨S, hS_fin, hS_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
    (lt_add_of_pos_right (hausdorffNoncompactness Q) (half_pos hδ))
  let e := hS_fin.toFinset.equivFin
  have hcov : HasDiamCover (2 * ε) Q hS_fin.toFinset.card := by
    refine hasDiamCover_iff.mpr ⟨fun i ↦ ball (e.symm i).val ε, fun x hx ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨s, hsS, hxs⟩ := hS_net x hx
      exact mem_iUnion.mpr ⟨e ⟨s, hS_fin.mem_toFinset.mpr hsS⟩, by simpa using hxs⟩
    · exact ⟨isBounded_ball, (diam_ball hε_pos.le).trans_eq rfl⟩
  rw [show 2 * ε = 2 * hausdorffNoncompactness Q + δ by dsimp [ε]; ring] at hcov
  exact kuratowskiMeasure_le_of_hasDiamCover
    (add_nonneg (mul_nonneg zero_le_two (hausdorffNoncompactness_nonneg Q)) hδ.le) hcov

private lemma eq_zero_iff_totallyBounded_of_sandwich (φ : Set X → ℝ) {Q : Set X} (hQ : IsBounded Q)
    (hlo : hausdorffNoncompactness Q ≤ φ Q) (hhi : φ Q ≤ 2 * hausdorffNoncompactness Q) :
    φ Q = 0 ↔ TotallyBounded Q := by
  rw [← hausdorffNoncompactness_eq_zero_iff hQ]
  have := hausdorffNoncompactness_nonneg Q; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A bounded set has Istrăţescu measure of noncompactness `0` iff it is totally bounded. -/
theorem istratescuNoncompactness_eq_zero_iff {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness Q = 0 ↔ TotallyBounded Q :=
  eq_zero_iff_totallyBounded_of_sandwich istratescuNoncompactness hQ
    (hausdorffNoncompactness_le_istratescuNoncompactness hQ)
    ((istratescuNoncompactness_le_kuratowskiMeasure hQ).trans
      (kuratowskiMeasure_le_two_mul_hausdorff hQ))

/-- In a complete pseudometric space, bounded `Q` has `β(Q) = 0` iff `closure Q` is compact. -/
theorem istratescuNoncompactness_eq_zero_iff_isCompact_closure [CompleteSpace X] {Q : Set X}
    (hQ : IsBounded Q) : istratescuNoncompactness Q = 0 ↔ IsCompact (closure Q) := by
  rw [istratescuNoncompactness_eq_zero_iff hQ, ← hausdorffNoncompactness_eq_zero_iff hQ,
    hausdorffNoncompactness_eq_zero_iff_isCompact_closure hQ]

private lemma infDist_finiteSubmodule_lt_of_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q S : Set E} (hS_fin : S.Finite) {t ε : ℝ} (ht : 0 < t) (htε : t < ε)
    (hnet : IsEpsNet ε (Q + t • closedBall (0 : E) 1) S) :
    ∀ q ∈ Q, ∃ p ∈ Submodule.span ℝ S, ‖q - p‖ < ε - t := by
  intro q hq; let F : Submodule ℝ E := Submodule.span ℝ S
  have hF_fd : FiniteDimensional ℝ F := .of_fg ⟨hS_fin.toFinset, by simp [F]⟩
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let K : Set E := Subtype.val '' closedBall (0 : F) (2 * ‖q‖)
  have h0K : (0 : E) ∈ K := ⟨0, by simp⟩
  obtain ⟨p, ⟨⟨p, hpF⟩, -, rfl⟩, hpinf⟩ := ((isCompact_closedBall (0 : F) (2 * ‖q‖)).image
    continuous_subtypeVal).exists_infDist_eq_dist ⟨0, h0K⟩ q
  have hp_best : ∀ z ∈ F, ‖q - p‖ ≤ ‖q - z‖ := fun z hzF ↦ by
    by_cases hz : ‖z‖ ≤ 2 * ‖q‖
    · rw [← dist_eq_norm, ← dist_eq_norm, ← hpinf]
      exact infDist_le_dist_of_mem ⟨⟨z, hzF⟩, mem_closedBall_zero_iff.mpr hz, rfl⟩
    · push Not at hz
      have : ‖q - p‖ ≤ ‖q‖ := by
        rw [← dist_eq_norm]; exact (hpinf ▸ infDist_le_dist_of_mem (x := q) h0K).trans (by simp)
      rw [norm_sub_rev q z]; linarith [norm_sub_norm_le z q]
  refine ⟨p, hpF, ?_⟩; set d := ‖q - p‖; rcases eq_or_ne d 0 with hd | hd
  · rw [hd]; linarith
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    let u : E := d⁻¹ • (q - p); have hu_mem : u ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
      exact (inv_mul_cancel₀ hd_pos.ne').le
    obtain ⟨s, hsS, hqs⟩ := hnet (q + t • u) (add_mem_add hq (smul_mem_smul_set hu_mem))
    let c : ℝ := 1 + t * d⁻¹; have hc_pos : 0 < c := by positivity
    let z : E := p + c⁻¹ • (s - p)
    have hcz : c • (q - z) = (q + t • u) - s := by
      simp only [z, c, u]; rw [sub_add_eq_sub_sub, smul_sub, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul, add_smul, one_smul, smul_smul]; abel
    have hle : d + t ≤ ‖(q + t • u) - s‖ := by
      calc d + t = c * d := by dsimp only [c]; field_simp [hd_pos.ne']
        _ ≤ c * ‖q - z‖ := mul_le_mul_of_nonneg_left
          (hp_best z (F.add_mem hpF (F.smul_mem _ (F.sub_mem (Submodule.subset_span hsS) hpF))))
          hc_pos.le
        _ = ‖c • (q - z)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        _ = ‖(q + t • u) - s‖ := by rw [hcz]
    rw [dist_eq_norm] at hqs; linarith

/-- **Ball-addition identity** in infinite-dimensional real normed spaces: for every nonempty
bounded set `Q` and every `t ≥ 0`, `χ(Q + t • closedBall 0 1) = χ(Q) + t`. -/
theorem hausdorffNoncompactness_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) {Q : Set E} (hQ_ne : Q.Nonempty)
    (hQ : IsBounded Q) {t : ℝ} (ht : 0 ≤ t) :
    hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) = hausdorffNoncompactness Q + t := by
  have hB : IsBounded (t • closedBall (0 : E) 1) := isBounded_smul_set t isBounded_closedBall
  refine le_antisymm ?_ ?_
  · calc hausdorffNoncompactness (Q + t • closedBall (0 : E) 1)
        ≤ hausdorffNoncompactness Q + hausdorffNoncompactness (t • closedBall (0 : E) 1) :=
      hausdorffNoncompactness_add_le hQ hB
      _ = hausdorffNoncompactness Q + ‖t‖ * hausdorffNoncompactness (closedBall (0 : E) 1) := by
        rw [hausdorffNoncompactness_smul t isBounded_closedBall]
      _ ≤ hausdorffNoncompactness Q + t * 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht]; gcongr
        exact hausdorffNoncompactness_closedBall_le 0 zero_le_one
      _ = hausdorffNoncompactness Q + t := by rw [mul_one]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [Set.zero_smul_set ⟨0, mem_closedBall_self zero_le_one⟩, add_zero, add_zero]
    · refine le_of_not_gt fun hlt ↦ ?_
      set ε := (hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) +
        (hausdorffNoncompactness Q + t)) / 2
      have hε_gt : hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) < ε := by
        dsimp only [ε]; linarith
      obtain ⟨q₀, hq₀⟩ := hQ_ne
      have hball_sub : closedBall q₀ t ⊆ Q + t • closedBall (0 : E) 1 := fun y hy ↦ by
        refine ⟨q₀, hq₀, t • (t⁻¹ • (y - q₀)), smul_mem_smul_set ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
          exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hy)
            (inv_nonneg.mpr ht_pos.le)).trans (inv_mul_cancel₀ ht_pos.ne').le
        · rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; dsimp; abel
      have ht_le : t ≤ hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) := by
        have hmon := hausdorffNoncompactness_mono hball_sub (IsBounded.add hQ hB)
        rwa [hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional
          (𝕜 := ℝ) hinf q₀ ht_pos.le] at hmon
      obtain ⟨S, hS_fin, hS_net⟩ :=
        hasFiniteEpsNet_of_hausdorffNoncompactness_lt (IsBounded.add hQ hB) hε_gt
      have happrox :=
        infDist_finiteSubmodule_lt_of_add_closedBall hS_fin ht_pos (ht_le.trans_lt hε_gt) hS_net
      let F : Submodule ℝ E := Submodule.span ℝ S
      have hF_fd : FiniteDimensional ℝ F := .of_fg ⟨hS_fin.toFinset, by simp [F]⟩
      have : ProperSpace F := FiniteDimensional.proper ℝ F
      obtain ⟨R, hR⟩ := hQ.subset_closedBall (0 : E); let M : ℝ := max ((ε - t) + R) 0
      have hK₀_tb : TotallyBounded (Subtype.val '' closedBall (0 : F) M) :=
        ((isCompact_closedBall (0 : F) M).image continuous_subtypeVal).totallyBounded
      have hQ_le : hausdorffNoncompactness Q ≤ ε - t := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨T, hT_fin, hT_net⟩ := totallyBounded_iff_hasFiniteEpsNet.mp hK₀_tb δ hδ
        refine hausdorffNoncompactness_le_of_hasFiniteEpsNet (by linarith)
          ⟨T, hT_fin, fun q hq ↦ ?_⟩
        obtain ⟨p, hpF, hqp⟩ := happrox q hq
        have hp_norm : ‖p‖ ≤ M := by
          have hqR : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp (hR hq)
          have hpq : ‖p - q‖ < ε - t := by rwa [norm_sub_rev]
          calc ‖p‖ = ‖(p - q) + q‖ := by congr 1; abel
            _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
            _ ≤ (ε - t) + R := add_le_add hpq.le hqR
            _ ≤ M := le_max_left _ _
        obtain ⟨w, hwT, hpw⟩ := hT_net p ⟨⟨p, hpF⟩, mem_closedBall_zero_iff.mpr hp_norm, rfl⟩
        exact ⟨w, hwT, (dist_triangle q p w).trans_lt (by rw [dist_eq_norm]; linarith)⟩
      dsimp only [ε] at hQ_le; linarith

end ComparisonAndBallAddition

section AxiomaticAndMinimal

/-- Axiomatic measure of noncompactness `φ : Set X → ℝ` on a topological bornology `X`:
nonnegative on bounded sets, vanishing on bounded sets iff their closure is compact, invariant
under closure, and subadditive with respect to binary unions (`φ(B₁ ∪ B₂) ≤ max (φ B₁) (φ B₂)`). -/
class IsTopologicalMNC {X : Type*} [TopologicalSpace X] [Bornology X]
    (φ : Set X → ℝ) : Prop where
  nonneg : ∀ B, IsBounded B → 0 ≤ φ B
  eq_zero_iff : ∀ B, IsBounded B → (φ B = 0 ↔ IsCompact (closure B))
  closure_eq : ∀ B, IsBounded B → φ (closure B) = φ B
  union_le : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) ≤ max (φ B₁) (φ B₂)

/-- Measure of noncompactness satisfying `φ(B₁ ∪ B₂) = max (φ B₁) (φ B₂)` on bounded sets. -/
class IsUnionMaxMNC {X : Type*} [TopologicalSpace X] [Bornology X]
    (φ : Set X → ℝ) : Prop extends IsTopologicalMNC φ where
  union_eq : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) = max (φ B₁) (φ B₂)

/-- Monotonicity of a union-max measure of noncompactness on bounded sets. -/
theorem IsUnionMaxMNC.mono {X : Type*} [TopologicalSpace X] [Bornology X] {φ : Set X → ℝ}
    [IsUnionMaxMNC φ] {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (hB₂ : IsBounded B₂) : φ B₁ ≤ φ B₂ := by
  have heq := IsUnionMaxMNC.union_eq (φ := φ) B₁ B₂ (IsBounded.subset hB₂ hsub) hB₂
  rw [union_eq_right.mpr hsub] at heq; exact heq ▸ le_max_left _ _

/-- Adding a finite set on the left leaves a union-max measure of noncompactness unchanged. -/
theorem IsUnionMaxMNC.union_finite_left {X : Type*} [TopologicalSpace X] [Bornology X] [R1Space X]
    {φ : Set X → ℝ} [IsUnionMaxMNC φ] {F B : Set X} (hF : F.Finite) (hB : IsBounded B) :
    φ (F ∪ B) = φ B := by
  rw [IsUnionMaxMNC.union_eq (φ := φ) F B hF.isBounded hB,
    (IsTopologicalMNC.eq_zero_iff (φ := φ) F hF.isBounded).mpr hF.isCompact.closure,
    max_eq_right (IsTopologicalMNC.nonneg (φ := φ) B hB)]

/-- Adding a finite set on the right leaves a union-max measure of noncompactness unchanged. -/
theorem IsUnionMaxMNC.union_finite_right {X : Type*} [TopologicalSpace X] [Bornology X] [R1Space X]
    {φ : Set X → ℝ} [IsUnionMaxMNC φ] {B F : Set X} (hB : IsBounded B) (hF : F.Finite) :
    φ (B ∪ F) = φ B := by
  rw [union_comm, IsUnionMaxMNC.union_finite_left (φ := φ) hF hB]

/-- `χ` on a complete pseudometric space is a union-max measure of noncompactness. -/
instance instIsUnionMaxMNCHausdorffNoncompactness {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (hausdorffNoncompactness : Set X → ℝ) where
  nonneg B _ := hausdorffNoncompactness_nonneg B
  eq_zero_iff _ := hausdorffNoncompactness_eq_zero_iff_isCompact_closure
  closure_eq _ := hausdorffNoncompactness_closure
  union_le _ _ h₁ h₂ := (hausdorffNoncompactness_union h₁ h₂).le
  union_eq _ _ := hausdorffNoncompactness_union

/-- `α` (`Metric.kuratowskiMeasure`) on a complete pseudometric space is a union-max measure of
noncompactness. -/
instance instIsUnionMaxMNCKuratowskiMeasure {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (kuratowskiMeasure : Set X → ℝ) where
  nonneg B _ := kuratowskiMeasure_nonneg B
  eq_zero_iff _ := kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded
  closure_eq B _ := kuratowskiMeasure_closure B
  union_le _ _ h₁ h₂ := (kuratowskiMeasure_union h₁ h₂).le
  union_eq _ _ := kuratowskiMeasure_union

/-- `β` on a complete pseudometric space is a union-max measure of noncompactness. -/
instance instIsUnionMaxMNCIstratescuNoncompactness {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (istratescuNoncompactness : Set X → ℝ) where
  nonneg B _ := istratescuNoncompactness_nonneg B
  eq_zero_iff _ := istratescuNoncompactness_eq_zero_iff_isCompact_closure
  closure_eq _ := istratescuNoncompactness_closure
  union_le _ _ h₁ h₂ := (istratescuNoncompactness_union h₁ h₂).le
  union_eq _ _ := istratescuNoncompactness_union

/-- An infinite bounded set `A` is `φ`-minimal if every infinite `B ⊆ A` has `φ B = φ A`. -/
@[expose]
def IsMinimalFor {X : Type*} [Bornology X] (φ : Set X → ℝ) (A : Set X) : Prop :=
  A.Infinite ∧ IsBounded A ∧ ∀ B ⊆ A, B.Infinite → φ B = φ A

/-- Definitional unfolding of `Metric.IsMinimalFor`. -/
lemma isMinimalFor_def {X : Type*} [Bornology X] {φ : Set X → ℝ} {A : Set X} :
    IsMinimalFor φ A ↔ A.Infinite ∧ IsBounded A ∧ ∀ B ⊆ A, B.Infinite → φ B = φ A :=
  Iff.rfl

/-- `φ` is minimalizable if every infinite bounded `A` has `φ`-minimal `B ⊆ A` with
`φ A - ε ≤ φ B`. -/
@[expose]
def IsMinimalizable {X : Type*} [Bornology X] (φ : Set X → ℝ) : Prop :=
  ∀ A : Set X, A.Infinite → IsBounded A → ∀ ε > 0, ∃ B ⊆ A, IsMinimalFor φ B ∧ φ A - ε ≤ φ B

/-- Definitional unfolding of `Metric.IsMinimalizable`. -/
lemma isMinimalizable_def {X : Type*} [Bornology X] {φ : Set X → ℝ} :
    IsMinimalizable φ ↔
      ∀ A : Set X, A.Infinite → IsBounded A → ∀ ε > 0,
        ∃ B ⊆ A, IsMinimalFor φ B ∧ φ A - ε ≤ φ B :=
  Iff.rfl

/-- `φ` is strictly minimalizable if every infinite bounded `A` has `φ`-minimal `B ⊆ A` with
`φ B = φ A`. -/
@[expose]
def IsStrictlyMinimalizable {X : Type*} [Bornology X] (φ : Set X → ℝ) : Prop :=
  ∀ A : Set X, A.Infinite → IsBounded A → ∃ B ⊆ A, IsMinimalFor φ B ∧ φ B = φ A

/-- Definitional unfolding of `Metric.IsStrictlyMinimalizable`. -/
lemma isStrictlyMinimalizable_def {X : Type*} [Bornology X] {φ : Set X → ℝ} :
    IsStrictlyMinimalizable φ ↔
      ∀ A : Set X, A.Infinite → IsBounded A → ∃ B ⊆ A, IsMinimalFor φ B ∧ φ B = φ A :=
  Iff.rfl

/-- Every strictly minimalizable functional is minimalizable. -/
theorem IsStrictlyMinimalizable.toIsMinimalizable {X : Type*} [Bornology X]
    {φ : Set X → ℝ} (h : IsStrictlyMinimalizable φ) : IsMinimalizable φ := fun A h1 h2 _ _ ↦
  let ⟨B, hBA, hmin, _⟩ := h A h1 h2; ⟨B, hBA, hmin, by linarith⟩

private lemma exists_infinite_monochromatic_pair (c : ℕ → ℕ → Bool) :
    ∃ (b : Bool) (f : ℕ → ℕ), StrictMono f ∧ ∀ i j : ℕ, i < j → c (f i) (f j) = b := by
  classical
  have hstep : ∀ S : Set ℕ, S.Infinite → Σ' (x : ℕ) (b : Bool) (T : Set ℕ),
      x ∈ S ∧ T ⊆ S ∧ T.Infinite ∧ (∀ y ∈ T, x < y) ∧ ∀ y ∈ T, c x y = b := fun S hS ↦ by
    have hex : ∃ x ∈ S, ∃ b : Bool, ∃ T ⊆ S,
        T.Infinite ∧ (∀ y ∈ T, x < y) ∧ ∀ y ∈ T, c x y = b := by
      obtain ⟨x, hxS⟩ := hS.nonempty; let S' : Set ℕ := {y ∈ S | x < y}
      have hS' : S'.Infinite := fun hfin ↦ hS ((hfin.union (finite_Iic x)).subset fun y hy ↦ by
        rcases lt_or_ge x y with hxy | hxy; exacts [Or.inl ⟨hy, hxy⟩, Or.inr hxy])
      rcases Set.infinite_union.mp (hS'.mono (fun y hy ↦ by
        cases h : c x y <;> simp [h, hy] :
          S' ⊆ {y ∈ S' | c x y = true} ∪ {y ∈ S' | c x y = false})) with hT | hT
      exacts [⟨x, hxS, true, _, (sep_subset _ _).trans (sep_subset _ _), hT,
        fun _ hy ↦ hy.1.2, fun _ hy ↦ hy.2⟩,
        ⟨x, hxS, false, _, (sep_subset _ _).trans (sep_subset _ _), hT,
        fun _ hy ↦ hy.1.2, fun _ hy ↦ hy.2⟩]
    let h1 := hex.choose_spec; let h2 := h1.2.choose_spec; let h3 := h2.choose_spec
    exact ⟨hex.choose, h1.2.choose, h2.choose, h1.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  let State := {S : Set ℕ // S.Infinite}
  let orbit : ℕ → State := Nat.rec ⟨univ, infinite_univ⟩
    fun _ s ↦ let r := hstep s.val s.property; ⟨r.2.2.1, r.2.2.2.2.2.1⟩
  let x : ℕ → ℕ := fun n ↦ (hstep (orbit n).val (orbit n).property).1
  let b : ℕ → Bool := fun n ↦ (hstep (orbit n).val (orbit n).property).2.1
  have horbit_lt : ∀ i j, i < j → (orbit j).val ⊆ (orbit (i + 1)).val := fun i j hij ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      exacts [(hstep (orbit j).val (orbit j).property).2.2.2.2.1.trans (ih h), Subset.rfl]
  obtain ⟨color, hI⟩ : ∃ color : Bool, {n | b n = color}.Infinite := by
    rcases Set.infinite_union.mp (infinite_univ.mono (fun n _ ↦ by
      cases h : b n <;> simp [h] :
        (univ : Set ℕ) ⊆ {n | b n = true} ∪ {n | b n = false})) with h1 | h2
    exacts [⟨true, h1⟩, ⟨false, h2⟩]
  obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_mem_of_infinite hI
  exact ⟨color, x ∘ g, (strictMono_nat_of_lt_succ fun n ↦
    (hstep (orbit n).val (orbit n).property).2.2.2.2.2.2.1 (x (n + 1)) (horbit_lt n (n +
        1) (lt_add_one n)
      (hstep (orbit (n + 1)).val (orbit (n + 1)).property).2.2.2.1)).comp hg_mono,
    fun i j hij ↦ ((hstep (orbit (g i)).val (orbit (g i)).property).2.2.2.2.2.2.2 (x (g j))
      (horbit_lt (g i) (g j) (hg_mono hij)
        (hstep (orbit (g j)).val (orbit (g j)).property).2.2.2.1)).trans (hg_mem i)⟩

private lemma exists_isMinimalFor_aux {X : Type*} [Bornology X] (φ : Set X → ℝ)
    (h_nonneg : ∀ B, IsBounded B → 0 ≤ φ B) (h_singleton : ∀ x : X, φ {x} = 0)
    (h_union : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) = max (φ B₁) (φ B₂))
    {A : Set X} (hA_inf : A.Infinite) (hA_bdd : IsBounded A) :
    ∃ B ⊆ A, IsMinimalFor φ B := by
  classical
  have h_mono : ∀ {B₁ B₂ : Set X}, B₁ ⊆ B₂ → IsBounded B₂ → φ B₁ ≤ φ B₂ := fun hsub hB₂ ↦ by
    have heq := h_union _ _ (IsBounded.subset hB₂ hsub) hB₂
    rw [union_eq_right.mpr hsub] at heq; exact heq ▸ le_max_left _ _
  have h_union_fin : ∀ {F B : Set X}, F.Finite → IsBounded B → φ (F ∪ B) = φ B := by
    intro F B hF hB; induction F, hF using Set.Finite.induction_on with
    | empty => simp
    | @insert x S _ hS ih =>
      rw [insert_union, ← singleton_union, h_union {x} (S ∪ B) isBounded_singleton
        (hS.isBounded.union hB), h_singleton x, ih, max_eq_right (h_nonneg B hB)]
  let μ : Set X → ℝ := fun S ↦ sInf (φ '' {C : Set X | C ⊆ S ∧ C.Infinite})
  have hμ_bdd : ∀ {S : Set X}, IsBounded S → BddBelow (φ '' {C : Set X | C ⊆ S ∧ C.Infinite}) :=
    fun hS ↦ ⟨0, by rintro _ ⟨D, ⟨hDS, _⟩, rfl⟩; exact h_nonneg D (IsBounded.subset hS hDS)⟩
  have hstep : ∀ (n : ℕ) (S : Set X), S ⊆ A → S.Infinite →
      ∃ C ⊆ S, ∃ x ∈ C, φ (C \ {x}) < μ S + 1 / ((n : ℝ) + 1) ∧ (C \ {x}).Infinite := by
    intro n S hSA hS_inf
    obtain ⟨_, ⟨C, ⟨hCS, hC_inf⟩, rfl⟩, hClt⟩ := (csInf_lt_iff
      (hμ_bdd (IsBounded.subset hA_bdd hSA)) ⟨φ S, S, ⟨Subset.rfl, hS_inf⟩, rfl⟩).mp
      (lt_add_of_pos_right (μ S) (Nat.one_div_pos_of_nat (n := n)))
    obtain ⟨x, hxC⟩ := hC_inf.nonempty
    have h1 := h_union_fin (F := {x}) (B := C \ {x}) (finite_singleton x)
      (IsBounded.subset hA_bdd (sdiff_subset.trans (hCS.trans hSA)))
    rw [singleton_union, insert_sdiff_singleton, insert_eq_of_mem hxC] at h1
    exact ⟨C, hCS, x, hxC, h1 ▸ hClt, hC_inf.sdiff (finite_singleton x)⟩
  let State := {S : Set X // S ⊆ A ∧ S.Infinite}
  let seq : ℕ → State := Nat.rec ⟨A, Subset.rfl, hA_inf⟩ fun n s ↦
    let h := hstep n s.val s.property.1 s.property.2; let y := h.choose_spec.2.choose
    ⟨h.choose \ {y}, sdiff_subset.trans (h.choose_spec.1.trans s.property.1),
      h.choose_spec.2.choose_spec.2.2⟩
  let x : ℕ → X :=
      fun n ↦ (hstep n (seq n).val (seq n).property.1 (seq n).property.2).choose_spec.2.choose
  have hstep_spec : ∀ n, (seq (n + 1)).val ⊆ (seq n).val ∧ x n ∈ (seq n).val ∧
      φ (seq (n + 1)).val < μ (seq n).val + 1 / ((n : ℝ) + 1) := fun n ↦ by
    set h := hstep n (seq n).val (seq n).property.1 (seq n).property.2
    exact ⟨sdiff_subset.trans h.choose_spec.1,
      h.choose_spec.1 h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2.1⟩
  have hseq_le : ∀ m n, m ≤ n → (seq n).val ⊆ (seq m).val := fun m n hmn ↦ by
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Subset.rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with h | rfl
      exacts [(hstep_spec n).1.trans (ih h), Subset.rfl]
  have hx_inj : Function.Injective x := fun m n hmn ↦ by
    by_contra hne; rcases lt_trichotomy m n with h | rfl | h
    · exact notMem_sdiff_of_mem (mem_singleton _) (hmn ▸ hseq_le (m + 1) n h (hstep_spec n).2.1)
    · exact hne rfl
    · exact notMem_sdiff_of_mem (mem_singleton _)
        (hmn.symm ▸ hseq_le (n + 1) m h (hstep_spec m).2.1)
  have hBA : range x ⊆ A := range_subset_iff.mpr fun n ↦ (seq n).property.1 (hstep_spec n).2.1
  have hB_bdd : IsBounded (range x) := IsBounded.subset hA_bdd hBA
  refine ⟨range x, hBA, infinite_range_of_injective hx_inj, hB_bdd, fun C hCB hC_inf ↦ ?_⟩
  refine le_antisymm (h_mono hCB hB_bdd) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let F : Set X := x '' Iic n; have hF_fin : F.Finite := (finite_Iic n).image x
  have hdiff_sub : range x \ F ⊆ (seq (n + 1)).val := by
    rintro _ ⟨⟨k, rfl⟩, hkF⟩
    exact hseq_le (n + 1) k (not_lt.mp fun h ↦ hkF (mem_image_of_mem x (Nat.lt_succ_iff.mp h)))
      (hstep_spec k).2.1
  have h1 : φ (range x) ≤ φ (seq (n + 1)).val := by
    have heq := h_union_fin (F := F) (B := range x \ F) hF_fin
      (IsBounded.subset hB_bdd sdiff_subset)
    rw [union_sdiff_cancel (image_subset_range x (Iic n))] at heq
    exact heq ▸ h_mono hdiff_sub (IsBounded.subset hA_bdd (seq (n + 1)).property.1)
  have h2 : μ (seq n).val ≤ φ (C \ F) :=
      csInf_le (hμ_bdd (IsBounded.subset hA_bdd (seq n).property.1))
    ⟨C \ F, ⟨(sdiff_subset_sdiff_left hCB).trans (hdiff_sub.trans (hstep_spec n).1),
      hC_inf.sdiff hF_fin⟩, rfl⟩
  have h3 : φ (C \ F) ≤ φ C := h_mono sdiff_subset (IsBounded.subset hB_bdd hCB)
  linarith [(hstep_spec n).2.2]

/-- **Diagonalization theorem for union-max measures of noncompactness**: for any functional `φ`
satisfying `IsUnionMaxMNC φ`, every infinite bounded set `A` contains a `φ`-minimal subset
`B ⊆ A`. -/
theorem exists_isMinimalFor_of_union_eq {X : Type*} [TopologicalSpace X] [Bornology X]
    [R1Space X] {φ : Set X → ℝ} [IsUnionMaxMNC φ] {A : Set X}
    (hA_inf : A.Infinite) (hA_bdd : IsBounded A) : ∃ B ⊆ A, IsMinimalFor φ B :=
  exists_isMinimalFor_aux φ IsTopologicalMNC.nonneg
    (fun x ↦ (IsTopologicalMNC.eq_zero_iff {x} isBounded_singleton).mpr
      isCompact_singleton.closure) IsUnionMaxMNC.union_eq hA_inf hA_bdd

/-- Every infinite bounded subset `A` of a pseudometric space contains an `α`-minimal subset
(`Metric.kuratowskiMeasure`), without requiring completeness. -/
theorem exists_isMinimalFor_kuratowskiMeasure {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA_inf : A.Infinite) (hA_bdd : IsBounded A) :
    ∃ B ⊆ A, IsMinimalFor kuratowskiMeasure B :=
  exists_isMinimalFor_aux kuratowskiMeasure (fun B _ ↦ kuratowskiMeasure_nonneg B)
    kuratowskiMeasure_singleton (fun _ _ hB₁ hB₂ ↦ kuratowskiMeasure_union hB₁ hB₂)
    hA_inf hA_bdd

private lemma istratescu_eq_kuratowskiMeasure_of_isMinimalFor {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA_bdd : IsBounded A) (hA_min : IsMinimalFor kuratowskiMeasure A) :
    istratescuNoncompactness A = kuratowskiMeasure A := by
  classical
  refine le_antisymm (istratescuNoncompactness_le_kuratowskiMeasure hA_bdd) ?_
  rcases (kuratowskiMeasure_nonneg A).eq_or_lt with h0 | hpos
  · rw [← h0]; exact istratescuNoncompactness_nonneg A
  · refine le_of_not_gt fun hlt ↦ ?_
    set r := (istratescuNoncompactness A + kuratowskiMeasure A) / 2
    have hr_pos : 0 < r := by have := istratescuNoncompactness_nonneg A; dsimp only [r]; linarith
    have : Infinite A := hA_min.1.to_subtype
    let a : ℕ → X := fun n ↦ (Infinite.natEmbedding A n : X)
    obtain ⟨b, f, hf_mono, hcol⟩ :=
      exists_infinite_monochromatic_pair fun i j ↦ decide (dist (a i) (a j) < r)
    let x : ℕ → X := a ∘ f
    have hx_inj : Function.Injective x :=
      (Subtype.coe_injective.comp (Infinite.natEmbedding A).injective).comp hf_mono.injective
    have hx_mem : ∀ n, x n ∈ A := fun n ↦ (Infinite.natEmbedding A (f n)).property
    cases b
    · have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hA_bdd ⟨x, hx_inj, hx_mem,
        fun n m hnm ↦ by
          rcases lt_trichotomy n m with h | rfl | h
          · exact not_lt.mp (decide_eq_false_iff_not.mp (hcol n m h))
          · exact False.elim (hnm rfl)
          · rw [dist_comm]; exact not_lt.mp (decide_eq_false_iff_not.mp (hcol m n h))⟩
      dsimp only [r] at hle; linarith
    · have hB_sub : range x ⊆ A := range_subset_iff.mpr hx_mem
      have hB_diam : diam (range x) ≤ r := diam_le_of_forall_dist_le hr_pos.le (by
        rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
        rcases lt_trichotomy n m with h | rfl | h
        exacts [(decide_eq_true_eq.mp (hcol n m h)).le, by simp [hr_pos.le],
          by rw [dist_comm]; exact (decide_eq_true_eq.mp (hcol m n h)).le])
      have hα_eq := hA_min.2.2 (range x) hB_sub (infinite_range_of_injective hx_inj)
      have hα_le := (kuratowskiMeasure_le_diam (range x)).trans hB_diam
      dsimp only [r] at hα_le; linarith

/-- **Benavides's Ramsey comparison theorem**: every bounded `α`-minimal set `A` is also
`β`-minimal and satisfies `β(A) = α(A)`. -/
theorem isMinimalFor_istratescu_of_kuratowskiMeasure {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA_bdd : IsBounded A) (hA_min : IsMinimalFor kuratowskiMeasure A) :
    IsMinimalFor istratescuNoncompactness A ∧
      istratescuNoncompactness A = kuratowskiMeasure A := by
  have hmain := istratescu_eq_kuratowskiMeasure_of_isMinimalFor hA_bdd hA_min
  refine ⟨⟨hA_min.1, hA_bdd, fun B hBA hB_inf ↦ ?_⟩, hmain⟩
  have hB_min : IsMinimalFor kuratowskiMeasure B :=
    ⟨hB_inf, IsBounded.subset hA_bdd hBA, fun C hCB hC_inf ↦
      (hA_min.2.2 C (hCB.trans hBA) hC_inf).trans (hA_min.2.2 B hBA hB_inf).symm⟩
  rw [istratescu_eq_kuratowskiMeasure_of_isMinimalFor (IsBounded.subset hA_bdd hBA) hB_min,
    hA_min.2.2 B hBA hB_inf, hmain]

/-- **Benavides's minimalizability theorem for `β`**: on any pseudometric space, the Istrăţescu
measure of noncompactness is minimalizable. -/
theorem isMinimalizable_istratescuNoncompactness {X : Type*} [PseudoMetricSpace X] :
    IsMinimalizable (istratescuNoncompactness : Set X → ℝ) := by
  intro A hA_inf hA_bdd ε hε
  rcases le_or_gt (istratescuNoncompactness A) ε with hle | hgt
  · obtain ⟨B, hBA, hB_minK⟩ := exists_isMinimalFor_kuratowskiMeasure hA_inf hA_bdd
    have := istratescuNoncompactness_nonneg B
    exact ⟨B, hBA,
      (isMinimalFor_istratescu_of_kuratowskiMeasure (IsBounded.subset hA_bdd hBA) hB_minK).1,
      by linarith⟩
  · obtain ⟨s, hs_gt, x, hx_inj, hx_mem, hx_sep⟩ :=
      exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
        (sub_nonneg.mpr hgt.le) (sub_lt_self _ hε)
    have hA'_sub : range x ⊆ A := range_subset_iff.mpr hx_mem
    obtain ⟨B, hBA', hB_minK⟩ := exists_isMinimalFor_kuratowskiMeasure
      (infinite_range_of_injective hx_inj) (IsBounded.subset hA_bdd hA'_sub)
    have hBA : B ⊆ A := hBA'.trans hA'_sub
    obtain ⟨hB_minB, -⟩ :=
      isMinimalFor_istratescu_of_kuratowskiMeasure (IsBounded.subset hA_bdd hBA) hB_minK
    have hI_inf : {n : ℕ | x n ∈ B}.Infinite := fun hfin ↦ hB_minB.1 ((hfin.image x).subset
      fun z hz ↦ by obtain ⟨n, rfl⟩ := hBA' hz; exact mem_image_of_mem x hz)
    exact ⟨B, hBA, hB_minB, hs_gt.le.trans (le_istratescuNoncompactness_of_isInfinitelySeparated
      (IsBounded.subset hA_bdd hBA)
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hI_inf fun _ hn ↦ hn))⟩

/-- **Benavides's strict minimalizability theorem for `χ`**: on any separable pseudometric space,
the Hausdorff measure of noncompactness is strictly minimalizable. -/
theorem isStrictlyMinimalizable_hausdorffNoncompactness {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] : IsStrictlyMinimalizable (hausdorffNoncompactness : Set X → ℝ) := by
  classical
  intro A hA_inf hA_bdd
  rcases (hausdorffNoncompactness_nonneg A).eq_or_lt with h0 | hpos
  · exact ⟨A, Subset.rfl, ⟨hA_inf, hA_bdd, fun B hBA _ ↦ le_antisymm
      (hausdorffNoncompactness_mono hBA hA_bdd) (h0 ▸ hausdorffNoncompactness_nonneg B)⟩, rfl⟩
  · have : Nonempty X := ⟨hA_inf.nonempty.some⟩
    let D : ℕ → X := TopologicalSpace.denseSeq X
    have hD_dense : DenseRange D := TopologicalSpace.denseRange_denseSeq X
    have hchoose : ∀ k : ℕ, ∃ z ∈ A,
        ∀ i < k, hausdorffNoncompactness A - 1 / ((k : ℝ) + 1) ≤ dist z (D i) := fun k ↦ by
      rcases le_or_gt (hausdorffNoncompactness A - 1 / ((k : ℝ) + 1)) 0 with hle | hgt
      · obtain ⟨z, hz⟩ := hA_inf.nonempty; exact ⟨z, hz, fun i _ ↦ hle.trans dist_nonneg⟩
      · have hnot : ¬ IsEpsNet (hausdorffNoncompactness A - 1 / ((k : ℝ) + 1)) A
            (D '' {i : ℕ | i < k}) := fun hnet ↦
          not_lt.mpr (hausdorffNoncompactness_le_of_hasFiniteEpsNet hgt
            ⟨_, (finite_lt_nat k).image D, hnet⟩) (sub_lt_self _ Nat.one_div_pos_of_nat)
        rw [isEpsNet_def] at hnot; push Not at hnot; obtain ⟨z, hzA, hz_dist⟩ := hnot
        exact ⟨z, hzA, fun i hi ↦ hz_dist (D i) (mem_image_of_mem D hi)⟩
    let x : ℕ → X := fun k ↦ (hchoose k).choose
    have hB_sub : range x ⊆ A := range_subset_iff.mpr fun k ↦ (hchoose k).choose_spec.1
    have hB_bdd : IsBounded (range x) := IsBounded.subset hA_bdd hB_sub
    have hkey : ∀ C : Set X, (∃ z : X, {k : ℕ | x k = z}.Infinite ∧ z ∈ C) ∨ C.Infinite →
        C ⊆ range x → hausdorffNoncompactness A ≤ hausdorffNoncompactness C := by
      intro C hC hCB; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T, hT_fin, hT_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt
        (IsBounded.subset hB_bdd hCB) (lt_add_of_pos_right _ (half_pos hε))
      have hT_dense : ∀ t : T, ∃ i : ℕ, dist (t : X) (D i) < ε / 4 := fun t ↦
        Metric.denseRange_iff.mp hD_dense (t : X) (ε / 4) (by positivity)
      have : Finite T := hT_fin.to_subtype
      let idx : T → ℕ := fun t ↦ (hT_dense t).choose
      obtain ⟨N, hN⟩ := (finite_range idx).bddAbove
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
      have hk_exists : ∃ k : ℕ, x k ∈ C ∧ max N M + 1 ≤ k := by
        rcases hC with ⟨z, hz_inf, hzC⟩ | hC_inf
        · obtain ⟨k, hk_eq, hk_gt⟩ := hz_inf.exists_gt (max N M + 1)
          exact ⟨k, hk_eq ▸ hzC, hk_gt.le⟩
        · have hK_inf : {k : ℕ | x k ∈ C}.Infinite := fun hfin ↦ hC_inf ((hfin.image x).subset
            fun z hz ↦ by obtain ⟨k, rfl⟩ := hCB hz; exact mem_image_of_mem x hz)
          obtain ⟨k, hkC, hk_gt⟩ := hK_inf.exists_gt (max N M + 1); exact ⟨k, hkC, hk_gt.le⟩
      obtain ⟨k, hkC, hk_ge⟩ := hk_exists; obtain ⟨t, htT, hxt⟩ := hT_net (x k) hkC
      let t' : T := ⟨t, htT⟩
      have hit_lt : idx t' < k := by
        have h1 : idx t' ≤ N := hN (mem_range_self t'); have h2 : N ≤ max N M := le_max_left N M
        omega
      have hk_lt : 1 / ((k : ℝ) + 1) < ε / 4 := (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((le_max_right N M).trans
          (Nat.le_of_succ_le hk_ge)))).trans_lt hM
      have h1 := (hchoose k).choose_spec.2 (idx t') hit_lt; have h2 := (hT_dense t').choose_spec
      linarith [dist_triangle (x k) t (D (idx t'))]
    have hB_inf : (range x).Infinite := by
      by_contra hB_fin; rw [not_infinite] at hB_fin
      apply (infinite_univ : ¬ (univ : Set ℕ).Finite)
      refine (hB_fin.biUnion fun z _ ↦ ?_).subset fun k _ ↦
        (mem_iUnion₂.mpr ⟨x k, mem_range_self k, rfl⟩ : k ∈ ⋃ z ∈ range x, {j : ℕ | x j = z})
      by_contra hz_inf
      have hle := hkey {z} (Or.inl ⟨z, hz_inf, mem_singleton z⟩) (singleton_subset_iff.mpr ‹_›)
      rw [hausdorffNoncompactness_singleton] at hle; linarith
    have hB_eq : hausdorffNoncompactness (range x) = hausdorffNoncompactness A :=
      le_antisymm (hausdorffNoncompactness_mono hB_sub hA_bdd)
        (hkey (range x) (Or.inr hB_inf) Subset.rfl)
    exact ⟨range x, hB_sub, ⟨hB_inf, hB_bdd, fun C hCB hC_inf ↦ le_antisymm
      (hausdorffNoncompactness_mono hCB hB_bdd) (hB_eq ▸ hkey C (Or.inr hC_inf) hCB)⟩, hB_eq⟩

end AxiomaticAndMinimal

end Metric
