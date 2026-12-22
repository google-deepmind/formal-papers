module

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Baire.BaireMeasurable

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Totally Imperfect Sets, Perfect Diameter Avoidance, and Oxtoby's Theorem

This module develops Bartoszyński–Judah diameter avoidance and Cantor fiber decompositions for
nonempty perfect subsets of complete metric spaces, compact perfect subsets of positive-measure
Lebesgue null-measurable subsets of $\mathbb{R}$, Kuratowski's totally imperfect sets
(`Descriptive.IsTotallyImperfect`), and topological, cardinal, Baire-category, and
measure-theoretic properties of Bernstein sets (`Descriptive.IsBernsteinSet`), culminating in
Oxtoby's non-measurability theorem on $\mathbb{R}$, failure of the property of Baire for Bernstein
sets in nonempty Polish spaces without isolated points, and the transfinite $\mathrm{ZFC}$
existence of Bernstein sets in arbitrary second-countable complete metric spaces.

## Main declarations

- `Perfect.infinite`, `Perfect.exists_pos_forall_not_subset_iUnion_of_diam_lt`,
  `Descriptive.cantorFiberMap`, `Perfect.exists_disjoint_family_isCompact_perfect_nonempty`,
  `MeasureTheory.NullMeasurableSet.exists_isCompact_perfect_nonempty_subset_of_volume_ne_zero`:
  Bartoszyński–Judah diameter avoidance, continuum-many disjoint compact perfect subsets, and
  compact perfect subsets of positive-measure Lebesgue null-measurable sets.
- `Descriptive.IsTotallyImperfect`, `Descriptive.isTotallyImperfect_iff`,
  `Descriptive.isTotallyImperfect_iff_forall_perfect_inter_compl_nonempty`,
  `Descriptive.IsTotallyImperfect.interior_eq_empty`,
  `Descriptive.IsTotallyImperfect.dense_compl`,
  `Descriptive.IsTotallyImperfect.volume_eq_zero_of_nullMeasurableSet_subset`: totally imperfect
  subsets of topological spaces and $\mathbb{R}$.
- `Descriptive.IsBernsteinSet.isTotallyImperfect`,
  `Descriptive.IsBernsteinSet.isTotallyImperfect_compl`,
  `Descriptive.isBernsteinSet_iff_isTotallyImperfect_and_compl`,
  `Descriptive.IsBernsteinSet.not_nullMeasurableSet`,
  `Descriptive.IsBernsteinSet.not_isMeagre`, `Descriptive.IsBernsteinSet.not_mem_residual`,
  `Descriptive.IsBernsteinSet.not_baireMeasurableSet`, `Descriptive.exists_isBernsteinSet`:
  total imperfection, Oxtoby's non-measurability theorem, non-Baire-measurability, and existence of
  Bernstein sets.

## References

* M. Laczkovich, *Translating measurable sets*, arXiv:2602.01190 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

section PerfectDiameterAvoidance

open Set Filter Metric Function Cardinal
open scoped Cardinal Topology

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Every nonempty perfect subset $P$ of a complete metric space $X$ is infinite. -/
theorem _root_.Perfect.infinite {P : Set X} (hP : Perfect P) (hne : P.Nonempty) : P.Infinite :=
  fun hfin ↦ not_countable_of_perfect_nonempty hP hne hfin.countable

/-- Every nonempty perfect subset $P$ of a complete metric space $X$ avoids countable covers of
arbitrarily small prescribed diameters: there exists $\varepsilon : \mathbb{N} \to (0, \infty)$
such that no sequence of bounded subsets $U_n \subseteq X$ with $\mathrm{diam}(U_n) < \varepsilon_n$
covers $P$. -/
theorem _root_.Perfect.exists_pos_forall_not_subset_iUnion_of_diam_lt {P : Set X} (hP : Perfect P)
    (hne : P.Nonempty) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      ∀ U : ℕ → Set X, (∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n) →
        ¬ P ⊆ ⋃ n, U n := by
  classical
  obtain ⟨f, hrange, hcont, hinj⟩ := hP.exists_nat_bool_injection hne
  have hex_eps (n : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℕ → Bool, x n ≠ y n → ε ≤ dist (f x) (f y) := by
    let S : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.1 n ≠ p.2 n}
    have hc : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 n, p.2 n)) :=
      ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)
    have hcomp : IsCompact S :=
      (IsClosed.preimage hc (isClosed_discrete {q : Bool × Bool | q.1 ≠ q.2})).isCompact
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp.exists_isMinOn
      ⟨(fun _ ↦ false, fun _ ↦ true), by simp [S]⟩
      (((hcont.comp continuous_fst).dist (hcont.comp continuous_snd)).continuousOn)
    exact ⟨dist (f p₀.1) (f p₀.2), dist_pos.mpr fun heq ↦ hp₀_mem (congrFun (hinj heq) n),
      fun x y hxy ↦ isMinOn_iff.mp hp₀_min (x, y) hxy⟩
  choose ε hε_pos hε_le using hex_eps
  refine ⟨ε, hε_pos, fun U hU hsub ↦ ?_⟩
  let b : ℕ → Bool := fun n ↦ if ∃ x : ℕ → Bool, x n = false ∧ f x ∈ U n then true else false
  obtain ⟨n, hbn⟩ := mem_iUnion.mp (hsub (hrange (mem_range_self b)))
  by_cases hex : ∃ x : ℕ → Bool, x n = false ∧ f x ∈ U n
  · have hbn_eq : b n = true := by simp only [b, hex, ↓reduceIte]
    rcases hex with ⟨x, hxn, hfx⟩
    exact not_lt_of_ge (hε_le n x b (by simp [hxn, hbn_eq]))
      ((Metric.dist_le_diam_of_mem (hU n).1 hfx hbn).trans_lt (hU n).2)
  · exact hex ⟨b, by simp only [b, hex, ↓reduceIte], hbn⟩

/-- Coordinate-interleaving map on $\{0, 1\}^{\mathbb{N}}$ placing $z$ on even coordinates and $w$
on odd coordinates. -/
def cantorFiberMap (z w : ℕ → Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then z (k / 2) else w (k / 2)

/-- Definitional equality unfolding `cantorFiberMap`. -/
lemma cantorFiberMap_def (z w : ℕ → Bool) (k : ℕ) :
    cantorFiberMap z w k = if k % 2 = 0 then z (k / 2) else w (k / 2) := rfl

/-- Evaluation of `cantorFiberMap` at even indices `2 * n`. -/
@[simp, grind =] lemma cantorFiberMap_two_mul (z w : ℕ → Bool) (n : ℕ) :
    cantorFiberMap z w (2 * n) = z n := by
  simp [cantorFiberMap]

/-- Evaluation of `cantorFiberMap` at odd indices `2 * n + 1`. -/
@[simp, grind =] lemma cantorFiberMap_two_mul_add_one (z w : ℕ → Bool) (n : ℕ) :
    cantorFiberMap z w (2 * n + 1) = w n := by
  simp [cantorFiberMap, Nat.add_mod, Nat.mul_add_div]

/-- For every fixed $z \in \{0, 1\}^{\mathbb{N}}$, `cantorFiberMap z` is continuous on the product
space $\{0, 1\}^{\mathbb{N}}$. -/
theorem continuous_cantorFiberMap (z : ℕ → Bool) : Continuous (cantorFiberMap z) :=
  continuous_pi_iff.mpr fun k ↦ by
    by_cases hk : k % 2 = 0 <;> simp only [cantorFiberMap, hk, ↓reduceIte]
    exacts [continuous_const, continuous_apply (k / 2)]

/-- Every nonempty perfect subset $P_0$ of a complete metric space $X$ contains a family
$(P_z)_{z \in \mathbb{N} \to \mathrm{Bool}}$ of pairwise disjoint nonempty compact perfect subsets
of $P_0$. -/
theorem _root_.Perfect.exists_disjoint_family_isCompact_perfect_nonempty {P₀ : Set X}
    (hP₀ : Perfect P₀) (hne : P₀.Nonempty) :
    ∃ P : (ℕ → Bool) → Set X,
      Pairwise (Disjoint on P) ∧
      ∀ z : ℕ → Bool, IsCompact (P z) ∧ Perfect (P z) ∧ (P z).Nonempty ∧ P z ⊆ P₀ := by
  obtain ⟨f, hrange, hcont, hinj⟩ := hP₀.exists_nat_bool_injection hne
  refine ⟨fun z ↦ range (f ∘ cantorFiberMap z), fun z₁ z₂ hz ↦ ?_, fun z ↦ ?_⟩
  · rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨⟨w₁, rfl⟩, ⟨w₂, hw⟩⟩
    exact hz (funext fun n ↦ by simpa using congrFun (hinj hw.symm) (2 * n))
  · have hc_z : Continuous (cantorFiberMap z) := continuous_cantorFiberMap z
    have hinj_z : Injective (f ∘ cantorFiberMap z) := hinj.comp fun w₁ w₂ h ↦
      funext fun n ↦ by simpa using congrFun h (2 * n + 1)
    have hcomp : IsCompact (range (f ∘ cantorFiberMap z)) := isCompact_range (hcont.comp hc_z)
    refine ⟨hcomp, ⟨hcomp.isClosed, preperfect_iff_nhds.mpr ?_⟩, range_nonempty _, ?_⟩
    · rintro _ ⟨w, rfl⟩ U hU
      let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
      have h_tendsto : Tendsto wSeq atTop (𝓝 w) :=
        tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
          fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
      obtain ⟨n, hnU⟩ := (((hcont.comp hc_z).tendsto w).comp h_tendsto).eventually hU |>.exists
      refine ⟨(f ∘ cantorFiberMap z) (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩,
        hinj_z.ne fun h ↦ ?_⟩
      have h_coord : wSeq n n = w n := congrFun h n
      simp [wSeq] at h_coord
    · rintro _ ⟨w, rfl⟩
      exact hrange (mem_range_self (cantorFiberMap z w))

end PerfectDiameterAvoidance

section RealPerfectAndPositiveMeasure

open Set

/-- Open-interval diameter avoidance for nonempty perfect subsets of $\mathbb{R}$. -/
theorem _root_.Perfect.exists_pos_forall_not_subset_iUnion_Ioo_real {P : Set ℝ} (hP : Perfect P)
    (hne : P.Nonempty) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      ∀ a b : ℕ → ℝ, (∀ n, b n - a n < ε n) → ¬ P ⊆ ⋃ n, Ioo (a n) (b n) := by
  obtain ⟨ε, hε_pos, hε_avoid⟩ := hP.exists_pos_forall_not_subset_iUnion_of_diam_lt hne
  refine ⟨ε, hε_pos, fun a b hab ↦
    hε_avoid (fun n ↦ Ioo (a n) (b n)) fun n ↦ ⟨Metric.isBounded_Ioo _ _, ?_⟩⟩
  rcases le_or_gt (a n) (b n) with hle | hgt
  · exact (Real.diam_Ioo hle).trans_lt (hab n)
  · simp [Ioo_eq_empty (not_lt.mpr hgt.le), hε_pos n]

/-- Closed-interval diameter avoidance for nonempty perfect subsets of $\mathbb{R}$. -/
theorem _root_.Perfect.exists_pos_forall_not_subset_iUnion_Icc_real {P : Set ℝ} (hP : Perfect P)
    (hne : P.Nonempty) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      ∀ a b : ℕ → ℝ, (∀ n, b n - a n < ε n) → ¬ P ⊆ ⋃ n, Icc (a n) (b n) := by
  obtain ⟨ε, hε_pos, hε_avoid⟩ := hP.exists_pos_forall_not_subset_iUnion_of_diam_lt hne
  refine ⟨ε, hε_pos, fun a b hab ↦
    hε_avoid (fun n ↦ Icc (a n) (b n)) fun n ↦ ⟨Metric.isBounded_Icc _ _, ?_⟩⟩
  rcases le_or_gt (a n) (b n) with hle | hgt
  · exact (Real.diam_Icc hle).trans_lt (hab n)
  · simp [Icc_eq_empty (not_le.mpr hgt), hε_pos n]

end RealPerfectAndPositiveMeasure

end Descriptive

namespace MeasureTheory.NullMeasurableSet

open Set MeasureTheory Cardinal Descriptive
open scoped Cardinal

/-- Every Lebesgue null-measurable subset $E \subseteq \mathbb{R}$ of positive measure contains a
nonempty compact perfect subset $P \subseteq E$ with $\mathrm{volume}(P) \ne 0$. -/
theorem exists_isCompact_perfect_nonempty_subset_of_volume_ne_zero
    {E : Set ℝ} (hE : NullMeasurableSet E volume) (hpos : volume E ≠ 0) :
    ∃ P ⊆ E, IsCompact P ∧ Perfect P ∧ P.Nonempty ∧ volume P ≠ 0 := by
  obtain ⟨E₀, hE₀_sub, hE₀_meas, hE₀_ae⟩ := hE.exists_measurable_subset_ae_eq
  obtain ⟨K, hK_sub, hK_comp, hK_pos⟩ :=
    hE₀_meas.exists_lt_isCompact (pos_iff_ne_zero.mpr (measure_congr hE₀_ae ▸ hpos))
  obtain ⟨V, P, hV_cnt, hP_perf, hKP⟩ :=
    exists_countable_union_perfect_of_isClosed hK_comp.isClosed
  have hPK : P ⊆ K := hKP ▸ subset_union_right
  have hP_pos : 0 < volume P := by
    calc 0 < volume K := hK_pos
      _ ≤ volume V + volume P := hKP ▸ measure_union_le V P
      _ = volume P := by rw [hV_cnt.measure_zero volume, zero_add]
  exact ⟨P, hPK.trans (hK_sub.trans hE₀_sub), hK_comp.of_isClosed_subset hP_perf.isClosed hPK,
    hP_perf, nonempty_of_measure_ne_zero hP_pos.ne', hP_pos.ne'⟩

/-- Every Lebesgue null-measurable subset $E \subseteq \mathbb{R}$ of positive measure has
cardinality equal to the continuum $\mathfrak{c}$. -/
theorem mk_eq_continuum_of_volume_ne_zero {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hpos : volume E ≠ 0) : #E = 𝔠 := by
  obtain ⟨P, hPE, _, hP_perf, hP_ne, _⟩ :=
    hE.exists_isCompact_perfect_nonempty_subset_of_volume_ne_zero hpos
  exact le_antisymm (TauCeti.mk_le_continuum_of_secondCountableTopology E)
    ((hP_perf.continuum_le_mk hP_ne).trans (Cardinal.mk_le_mk_of_subset hPE))

/-- Every Lebesgue null-measurable subset $E \subseteq \mathbb{R}$ of positive measure is
uncountable. -/
theorem not_countable_of_volume_ne_zero {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hpos : volume E ≠ 0) : ¬ E.Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff,
    hE.mk_eq_continuum_of_volume_ne_zero hpos, not_le]
  exact Cardinal.aleph0_lt_continuum

end MeasureTheory.NullMeasurableSet

namespace Descriptive

section TotallyImperfectTopology

open Set Filter
open scoped Topology

/-- A subset $A$ of a topological space $X$ is **totally imperfect** (`IsTotallyImperfect A`) if
$A$ contains no nonempty perfect subset $P \subseteq X$. -/
def IsTotallyImperfect {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ P : Set X, Perfect P → P.Nonempty → ¬ P ⊆ A

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Definitional equality unfolding `IsTotallyImperfect`. -/
lemma isTotallyImperfect_def (A : Set X) :
    IsTotallyImperfect A = (∀ P : Set X, Perfect P → P.Nonempty → ¬ P ⊆ A) := rfl

/-- Unfolding characterization for `IsTotallyImperfect`. -/
@[simp, grind =] theorem isTotallyImperfect_iff {A : Set X} :
    IsTotallyImperfect A ↔ ∀ P : Set X, Perfect P → P.Nonempty → ¬ P ⊆ A := Iff.rfl

/-- A totally imperfect subset $A \subseteq X$ contains no nonempty perfect subset
$P \subseteq X$. -/
theorem IsTotallyImperfect.not_subset_of_perfect {A P : Set X} (hA : IsTotallyImperfect A)
    (hP : Perfect P) (hne : P.Nonempty) : ¬ P ⊆ A :=
  hA P hP hne

/-- A subset $A \subseteq X$ is totally imperfect if and only if its complement $A^\complement$
intersects every nonempty perfect subset $P \subseteq X$. -/
theorem isTotallyImperfect_iff_forall_perfect_inter_compl_nonempty {A : Set X} :
    IsTotallyImperfect A ↔ ∀ P : Set X, Perfect P → P.Nonempty → (P ∩ Aᶜ).Nonempty := by
  refine ⟨fun hA P hP hne ↦ ?_, fun h P hP hne hsub ↦ ?_⟩
  · rw [← ne_empty_iff_nonempty]
    intro h_empty
    exact hA P hP hne
      (disjoint_compl_right_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr h_empty))
  · obtain ⟨x, hxP, hxAc⟩ := h P hP hne
    exact hxAc (hsub hxP)

/-- The empty subset of any topological space is totally imperfect. -/
@[grind .] theorem isTotallyImperfect_empty : IsTotallyImperfect (∅ : Set X) :=
  fun _ _ hne hsub ↦ hne.ne_empty (subset_empty_iff.mp hsub)

/-- Subsets of totally imperfect sets are totally imperfect. -/
theorem IsTotallyImperfect.mono {A B : Set X} (hB : IsTotallyImperfect B) (hAB : A ⊆ B) :
    IsTotallyImperfect A :=
  fun P hP hne hPA ↦ hB P hP hne (hPA.trans hAB)

private lemma homeomorph_perfect_image (e : X ≃ₜ Y) {P : Set X} (hP : Perfect P) :
    Perfect (e '' P) := by
  refine ⟨e.isClosed_image.mpr hP.isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x, hxP, rfl⟩ U hU
  obtain ⟨z, ⟨hzU, hzP⟩, hzx⟩ :=
    preperfect_iff_nhds.mp hP.preperfect x hxP (e ⁻¹' U)
        (e.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨e z, ⟨hzU, mem_image_of_mem e hzP⟩, e.injective.ne hzx⟩

/-- Homeomorphisms preserve and reflect totally imperfect subsets under direct image. -/
@[grind =] theorem _root_.Homeomorph.isTotallyImperfect_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsTotallyImperfect (e '' A) ↔ IsTotallyImperfect A := by
  refine ⟨fun h P hP hne hPA ↦
    h (e '' P) (homeomorph_perfect_image e hP) (hne.image e) (image_mono hPA),
    fun h Q hQ hne hQA ↦ ?_⟩
  refine h (e.symm '' Q) (homeomorph_perfect_image e.symm hQ) (hne.image e.symm) ?_
  rintro x ⟨y, hyQ, rfl⟩
  obtain ⟨a, haA, hay⟩ := hQA hyQ
  simpa [← hay] using haA

end TotallyImperfectTopology

section TotallyImperfectPerfectSpace

open Set

variable {X : Type*} [TopologicalSpace X] [PerfectSpace X]

/-- In a topological space without isolated points, every closed subset of a totally imperfect set
has empty interior. -/
theorem IsTotallyImperfect.interior_eq_empty_of_isClosed_subset {A F : Set X}
    (hA : IsTotallyImperfect A) (hF : IsClosed F) (hsub : F ⊆ A) :
    interior F = ∅ := by
  by_contra! hne
  exact hA.not_subset_of_perfect isOpen_interior.perfect_closure hne.closure
    ((hF.closure_subset_iff.mpr interior_subset).trans hsub)

/-- In a topological space without isolated points, every closed subset of a totally imperfect set
is nowhere dense. -/
theorem IsTotallyImperfect.isNowhereDense_of_isClosed_subset {A F : Set X}
    (hA : IsTotallyImperfect A) (hF : IsClosed F) (hsub : F ⊆ A) :
    IsNowhereDense F :=
  hF.isNowhereDense_iff.mpr (hA.interior_eq_empty_of_isClosed_subset hF hsub)

/-- In a nonempty topological space without isolated points, the full space is not totally
imperfect. -/
@[grind .] theorem not_isTotallyImperfect_univ [Nonempty X] : ¬ IsTotallyImperfect (univ : Set X) :=
  fun h ↦ h univ (PerfectSpace.univ_perfect X) univ_nonempty (subset_univ _)

/-- In a regular topological space without isolated points, every totally imperfect subset has
empty interior. -/
theorem IsTotallyImperfect.interior_eq_empty [RegularSpace X] {A : Set X}
    (hA : IsTotallyImperfect A) : interior A = ∅ := by
  by_contra! hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds hx)
  have hx_int : x ∈ interior F := mem_interior_iff_mem_nhds.mpr hF_nhds
  rwa [hA.interior_eq_empty_of_isClosed_subset hF_closed (hF_sub.trans interior_subset)] at hx_int

/-- In a regular topological space without isolated points, the complement of every totally
imperfect subset is dense. -/
theorem IsTotallyImperfect.dense_compl [RegularSpace X] {A : Set X}
    (hA : IsTotallyImperfect A) : Dense Aᶜ := by
  rw [dense_iff_closure_eq, closure_compl, hA.interior_eq_empty, compl_empty]

end TotallyImperfectPerfectSpace

section BernsteinMetricProperties

open Set Cardinal
open scoped Cardinal

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Every countable subset of a complete metric space is totally imperfect. -/
theorem _root_.Set.Countable.isTotallyImperfect {A : Set X} (hA : A.Countable) :
    IsTotallyImperfect A :=
  fun _ hP hne hPA ↦ not_countable_of_perfect_nonempty hP hne (hA.mono hPA)

/-- In a complete metric space, every Bernstein set is totally imperfect. -/
theorem IsBernsteinSet.isTotallyImperfect {B : Set X} (hB : IsBernsteinSet B) :
    IsTotallyImperfect B :=
  isTotallyImperfect_iff_forall_perfect_inter_compl_nonempty.mpr fun _ hP hne ↦
    hB.inter_compl_perfect_nonempty hP hne

/-- In a complete metric space, the complement of every Bernstein set is totally imperfect. -/
theorem IsBernsteinSet.isTotallyImperfect_compl {B : Set X} (hB : IsBernsteinSet B) :
    IsTotallyImperfect Bᶜ :=
  hB.compl.isTotallyImperfect

/-- In a complete metric space, no Bernstein set contains a nonempty perfect subset. -/
theorem IsBernsteinSet.not_subset_of_perfect {B P : Set X} (hB : IsBernsteinSet B)
    (hP : Perfect P) (hne : P.Nonempty) : ¬ P ⊆ B :=
  hB.isTotallyImperfect.not_subset_of_perfect hP hne

/-- In a second-countable complete metric space $X$, a subset $B \subseteq X$ is a Bernstein set if
and only if both $B$ and $B^\complement$ are totally imperfect. -/
theorem isBernsteinSet_iff_isTotallyImperfect_and_compl [SecondCountableTopology X] {B : Set X} :
    IsBernsteinSet B ↔ IsTotallyImperfect B ∧ IsTotallyImperfect Bᶜ := by
  rw [isBernsteinSet_iff_perfect, isTotallyImperfect_iff_forall_perfect_inter_compl_nonempty,
    isTotallyImperfect_iff_forall_perfect_inter_compl_nonempty, compl_compl]
  exact ⟨fun h ↦ ⟨fun P hP hne ↦ (h P hP hne).2, fun P hP hne ↦ (h P hP hne).1⟩,
    fun h P hP hne ↦ ⟨h.2 P hP hne, h.1 P hP hne⟩⟩

/-- In a complete metric space without isolated points, every closed subset of a Bernstein set has
empty interior. -/
theorem IsBernsteinSet.interior_eq_empty_of_isClosed_subset [PerfectSpace X] {B F : Set X}
    (hB : IsBernsteinSet B) (hF : IsClosed F) (hsub : F ⊆ B) :
    interior F = ∅ :=
  hB.isTotallyImperfect.interior_eq_empty_of_isClosed_subset hF hsub

/-- In a complete metric space without isolated points, every closed subset of a Bernstein set is
nowhere dense. -/
theorem IsBernsteinSet.isNowhereDense_of_isClosed_subset [PerfectSpace X] {B F : Set X}
    (hB : IsBernsteinSet B) (hF : IsClosed F) (hsub : F ⊆ B) :
    IsNowhereDense F :=
  hB.isTotallyImperfect.isNowhereDense_of_isClosed_subset hF hsub

/-- In a complete metric space without isolated points, every Bernstein set has empty interior. -/
theorem IsBernsteinSet.interior_eq_empty [PerfectSpace X] {B : Set X} (hB : IsBernsteinSet B) :
    interior B = ∅ :=
  hB.isTotallyImperfect.interior_eq_empty

/-- In a complete metric space without isolated points, every Bernstein set is dense. -/
theorem IsBernsteinSet.dense [PerfectSpace X] {B : Set X} (hB : IsBernsteinSet B) : Dense B := by
  simpa using hB.compl.isTotallyImperfect.dense_compl

/-- In a nonempty complete metric space without isolated points, every Bernstein set has
cardinality at least the continuum $\mathfrak{c}$. -/
theorem IsBernsteinSet.continuum_le_mk [PerfectSpace X] [Nonempty X] {B : Set X}
    (hB : IsBernsteinSet B) : 𝔠 ≤ #B := by
  obtain ⟨P, hdisj, hP⟩ :=
    (PerfectSpace.univ_perfect X).exists_disjoint_family_isCompact_perfect_nonempty univ_nonempty
  choose x hx using fun z : ℕ → Bool ↦ hB.inter_perfect_nonempty (hP z).2.1 (hP z).2.2.1
  have hinj : Function.Injective (fun z : ℕ → Bool ↦ (⟨x z, (hx z).2⟩ : B)) := fun z₁ z₂ h_eq ↦ by
    have hx_eq : x z₁ = x z₂ := congrArg Subtype.val h_eq
    by_contra hz
    exact Set.disjoint_left.mp (hdisj hz) (hx z₁).1 (hx_eq ▸ (hx z₂).1)
  have hle : Cardinal.lift.{_, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, _} #B :=
    Cardinal.lift_mk_le'.mpr ⟨⟨fun z : ℕ → Bool ↦ (⟨x z, (hx z).2⟩ : B), hinj⟩⟩
  simpa using hle

/-- In a nonempty complete metric space without isolated points, every Bernstein set is
uncountable. -/
theorem IsBernsteinSet.not_countable [PerfectSpace X] [Nonempty X] {B : Set X}
    (hB : IsBernsteinSet B) : ¬ B.Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, not_le]
  exact Cardinal.aleph0_lt_continuum.trans_le hB.continuum_le_mk

/-- In a nonempty complete metric space without isolated points, no Bernstein set is closed. -/
theorem IsBernsteinSet.not_isClosed [PerfectSpace X] [Nonempty X] {B : Set X}
    (hB : IsBernsteinSet B) : ¬ IsClosed B :=
  fun hclosed ↦ hB.not_countable (hB.countable_of_isClosed_of_subset hclosed Subset.rfl)

/-- In a nonempty complete metric space without isolated points, the empty set is not a Bernstein
set. -/
theorem not_isBernsteinSet_empty [PerfectSpace X] [Nonempty X] : ¬ IsBernsteinSet (∅ : Set X) :=
  fun hB ↦ not_isTotallyImperfect_univ (compl_empty (α := X) ▸ hB.compl.isTotallyImperfect)

/-- In a nonempty complete metric space without isolated points, the full space is not a Bernstein
set. -/
theorem not_isBernsteinSet_univ [PerfectSpace X] [Nonempty X] : ¬ IsBernsteinSet (univ : Set X) :=
  fun hB ↦ not_isTotallyImperfect_univ hB.isTotallyImperfect

end BernsteinMetricProperties

section BernsteinBaireCategory

open Filter MeasureTheory Set TopologicalSpace
open scoped Cardinal Topology

private lemma isMeagre_of_countable_perfectSpace {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {C : Set X} (hC : C.Countable) : IsMeagre C := by
  have hsingleton : ∀ x : X, IsNowhereDense ({x} : Set X) := fun x ↦ by
    rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro y hy
    have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
    have hopen : IsOpen ({x} : Set X) :=
      interior_eq_iff_isOpen.mp
        (Subset.antisymm interior_subset (singleton_subset_iff.mpr (hyx ▸ hy)))
    have hacc : AccPt x (𝓟 univ) := PerfectSpace.univ_preperfect x (mem_univ x)
    rw [accPt_iff_nhds] at hacc
    obtain ⟨z, ⟨hzx, _⟩, hne⟩ := hacc {x} (hopen.mem_nhds (mem_singleton x))
    exact hne (mem_singleton_iff.mp hzx)
  rw [← biUnion_of_singleton C]
  exact isMeagre_biUnion hC fun x _ ↦ (hsingleton x).isMeagre

/-- In a Polish space without isolated points, the intersection of any nonempty open set with any
comeager set contains an uncountable closed subset. -/
theorem exists_isClosed_not_countable_subset_inter_of_mem_residual {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [PerfectSpace X] {U R : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hR : R ∈ residual X) :
    ∃ F ⊆ U ∩ R, IsClosed F ∧ ¬ F.Countable := by
  obtain ⟨G, hGR, hG_gδ, hG_dense⟩ := mem_residual.mp hR
  let S : Set X := U ∩ G
  have hS_gδ : IsGδ S := hU.isGδ.inter hG_gδ
  have : PolishSpace S := hS_gδ.polishSpace
  have hS_ana : AnalyticSet S := by
    rw [← Subtype.range_val (s := S), ← image_univ]
    exact isClosed_univ.analyticSet.image_of_continuous continuous_subtypeVal
  have hS_unc : ¬ S.Countable := by
    intro hcnt
    have hGc_meagre : IsMeagre Gᶜ := by
      rw [IsMeagre, compl_compl]
      exact residual_of_dense_Gδ hG_gδ hG_dense
    have hU_sub : U ⊆ S ∪ Gᶜ := fun x hx ↦ by
      by_cases hxG : x ∈ G
      · exact Or.inl ⟨hx, hxG⟩
      · exact Or.inr hxG
    exact not_isMeagre_of_isOpen hU hUne
      (((isMeagre_of_countable_perfectSpace hcnt).union hGc_meagre).mono hU_sub)
  obtain ⟨f, hfS, hf_cont, hf_inj⟩ := hS_ana.exists_nat_bool_injection_of_not_countable hS_unc
  refine ⟨range f, hfS.trans (inter_subset_inter_right U hGR), (isCompact_range hf_cont).isClosed,
    fun hrf_cnt ↦ ?_⟩
  have huniv_cnt : (univ : Set (ℕ → Bool)).Countable :=
    (mapsTo_image f univ).countable_of_injOn hf_inj.injOn (by simpa using hrf_cnt)
  have hle : #(ℕ → Bool) ≤ ℵ₀ := by
    simpa using huniv_cnt.le_aleph0
  simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
    Cardinal.two_power_aleph0] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- In a nonempty Polish space without isolated points, no Bernstein set is comeager. -/
theorem IsBernsteinSet.not_mem_residual {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [PerfectSpace X] [Nonempty X] {B : Set X} (hB : IsBernsteinSet B) :
    B ∉ residual X := by
  intro hBr
  obtain ⟨F, hFB, hFc, hFunc⟩ :=
    exists_isClosed_not_countable_subset_inter_of_mem_residual isOpen_univ univ_nonempty hBr
  exact hFunc (hB.countable_of_isClosed_of_subset hFc (hFB.trans inter_subset_right))

/-- In a nonempty Polish space without isolated points, no Bernstein set is meager. -/
theorem IsBernsteinSet.not_isMeagre {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [PerfectSpace X] [Nonempty X] {B : Set X} (hB : IsBernsteinSet B) :
    ¬ IsMeagre B :=
  fun hm ↦ hB.compl.not_mem_residual hm

/-- In a nonempty Polish space without isolated points, no Bernstein set has the property of Baire
(`BaireMeasurableSet`). -/
theorem IsBernsteinSet.not_baireMeasurableSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [PerfectSpace X] [Nonempty X] {B : Set X} (hB : IsBernsteinSet B) :
    ¬ BaireMeasurableSet B := by
  intro hBm
  obtain ⟨U, hUo, hBU⟩ := hBm.residualEq_isOpen
  have hR : {x : X | x ∈ B ↔ x ∈ U} ∈ residual X := Filter.eventuallyEqSet_iff.mp hBU
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · refine hB.not_isMeagre ?_
    exact Filter.mem_of_superset hR fun x hx ↦ by simpa using hx
  · obtain ⟨F, hFUR, hFc, hFunc⟩ :=
      exists_isClosed_not_countable_subset_inter_of_mem_residual hUo hUne hR
    have hFB : F ⊆ B := fun x hx ↦ by
      obtain ⟨hxU, hxiff⟩ := hFUR hx
      exact hxiff.mpr hxU
    exact hFunc (hB.countable_of_isClosed_of_subset hFc hFB)

/-- The canonical Bernstein subset `bernsteinSetReal ⊆ ℝ` lacks the property of Baire. -/
theorem not_baireMeasurableSet_bernsteinSetReal : ¬ BaireMeasurableSet bernsteinSetReal :=
  isBernsteinSet_bernsteinSetReal.not_baireMeasurableSet

end BernsteinBaireCategory

section OxtobyAndExistence

open Set MeasureTheory Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/-- Every Bernstein subset $B \subseteq \mathbb{R}$ has cardinality $\mathfrak{c}$. -/
theorem IsBernsteinSet.mk_eq_continuum_real {B : Set ℝ} (hB : IsBernsteinSet B) : #B = 𝔠 :=
  le_antisymm (TauCeti.mk_le_continuum_of_secondCountableTopology B) hB.continuum_le_mk

/-- Every Lebesgue null-measurable subset $E \subseteq A$ of a totally imperfect subset
$A \subseteq \mathbb{R}$ has Lebesgue measure zero. -/
theorem IsTotallyImperfect.volume_eq_zero_of_nullMeasurableSet_subset {A E : Set ℝ}
    (hA : IsTotallyImperfect A) (hE : NullMeasurableSet E volume) (hsub : E ⊆ A) :
    volume E = 0 := by
  by_contra hpos
  obtain ⟨P, hPE, _, hP_perf, hP_ne, _⟩ :=
    hE.exists_isCompact_perfect_nonempty_subset_of_volume_ne_zero hpos
  exact hA.not_subset_of_perfect hP_perf hP_ne (hPE.trans hsub)

/-- Every Borel/Lebesgue measurable subset $E \subseteq A$ of a totally imperfect subset
$A \subseteq \mathbb{R}$ has Lebesgue measure zero. -/
theorem IsTotallyImperfect.volume_eq_zero_of_measurableSet_subset {A E : Set ℝ}
    (hA : IsTotallyImperfect A) (hE : MeasurableSet E) (hsub : E ⊆ A) : volume E = 0 :=
  hA.volume_eq_zero_of_nullMeasurableSet_subset hE.nullMeasurableSet hsub

/-- Every Lebesgue null-measurable subset $E \subseteq B$ of a Bernstein set
$B \subseteq \mathbb{R}$ has Lebesgue measure zero. -/
theorem IsBernsteinSet.volume_eq_zero_of_nullMeasurableSet_subset {B E : Set ℝ}
    (hB : IsBernsteinSet B) (hE : NullMeasurableSet E volume) (hsub : E ⊆ B) : volume E = 0 :=
  hB.isTotallyImperfect.volume_eq_zero_of_nullMeasurableSet_subset hE hsub

/-- Every Borel/Lebesgue measurable subset $E \subseteq B$ of a Bernstein set
$B \subseteq \mathbb{R}$ has Lebesgue measure zero. -/
theorem IsBernsteinSet.volume_eq_zero_of_measurableSet_subset {B E : Set ℝ}
    (hB : IsBernsteinSet B) (hE : MeasurableSet E) (hsub : E ⊆ B) : volume E = 0 :=
  hB.isTotallyImperfect.volume_eq_zero_of_measurableSet_subset hE hsub

/-- Every Bernstein set $B \subseteq \mathbb{R}$ has strictly positive outer Lebesgue measure. -/
theorem IsBernsteinSet.volume_ne_zero {B : Set ℝ} (hB : IsBernsteinSet B) : volume B ≠ 0 := by
  intro hB0
  have hBc0 : volume Bᶜ = 0 :=
    hB.compl.volume_eq_zero_of_nullMeasurableSet_subset (NullMeasurableSet.of_null hB0).compl
      Subset.rfl
  have huniv0 : volume (univ : Set ℝ) = 0 := nonpos_iff_eq_zero.mp <| by
    calc
      volume (univ : Set ℝ) = volume (B ∪ Bᶜ) := by rw [union_compl_self]
      _ ≤ volume B + volume Bᶜ := measure_union_le B Bᶜ
      _ = 0 := by rw [hB0, hBc0, add_zero]
  exact ENNReal.top_ne_zero (Real.volume_univ ▸ huniv0)

/-- **Oxtoby's Theorem**: No Bernstein set $B \subseteq \mathbb{R}$ is Lebesgue null-measurable. -/
theorem IsBernsteinSet.not_nullMeasurableSet {B : Set ℝ} (hB : IsBernsteinSet B) :
    ¬ NullMeasurableSet B volume :=
  fun hmeas ↦ hB.volume_ne_zero (hB.volume_eq_zero_of_nullMeasurableSet_subset hmeas Subset.rfl)

/-- No Bernstein set $B \subseteq \mathbb{R}$ is Borel/Lebesgue measurable. -/
theorem IsBernsteinSet.not_measurableSet {B : Set ℝ} (hB : IsBernsteinSet B) : ¬ MeasurableSet B :=
  fun hmeas ↦ hB.not_nullMeasurableSet hmeas.nullMeasurableSet

private def bernsteinAvoidSet {X : Type u} {I : Type u} [LT I] {i : I}
    (prev : {j : I // j < i} → X × X) : Set X :=
  range (fun j ↦ (prev j).1) ∪ range (fun j ↦ (prev j).2)

private lemma exists_pair_sdiff_bernsteinAvoidSet {X : Type u} [MetricSpace X] [CompleteSpace X]
    {P : Set X} (hP : Perfect P) (hne : P.Nonempty) {i : (Cardinal.continuum.{u}).ord.ToType}
    (prev : {j : (Cardinal.continuum.{u}).ord.ToType // j < i} → X × X) :
    ∃ p : X × X,
      p.1 ∈ P \ bernsteinAvoidSet prev ∧ p.2 ∈ P \ bernsteinAvoidSet prev ∧ p.2 ≠ p.1 := by
  have hlt : #{j : (Cardinal.continuum.{u}).ord.ToType // j < i} < 𝔠 :=
    (Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  have hS : #(bernsteinAvoidSet prev) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (Cardinal.mk_range_le.trans_lt hlt) (Cardinal.mk_range_le.trans_lt hlt))
  have hnt : (P \ bernsteinAvoidSet prev).Nontrivial := by
    rw [← Set.nontrivial_coe_sort, ← Cardinal.one_lt_iff_nontrivial]
    by_contra! hle
    have hP_le : #P ≤ #(P \ bernsteinAvoidSet prev : Set X) + #(bernsteinAvoidSet prev) :=
      (Cardinal.mk_le_mk_of_subset fun x hx ↦ by
        by_cases h : x ∈ bernsteinAvoidSet prev <;> aesop).trans (Cardinal.mk_union_le _ _)
    exact not_lt_of_ge (hP.continuum_le_mk hne) (hP_le.trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (hle.trans_lt (Cardinal.nat_lt_continuum 1)) hS))
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact ⟨(x, y), hx, hy, hxy.symm⟩

/-- **Existence of Bernstein Sets in Complete Second-Countable Metric Spaces**: Every
second-countable complete metric space $X$ possesses a Bernstein subset $B \subseteq X$. -/
theorem exists_isBernsteinSet (X : Type u) [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] : ∃ B : Set X, IsBernsteinSet B := by
  classical
  simp_rw [isBernsteinSet_iff_perfect]
  let Perf := {P : Set X | Perfect P ∧ P.Nonempty}
  rcases isEmpty_or_nonempty Perf with hEmpty | hNonempty
  · exact ⟨∅, fun P hP hne ↦ (hEmpty.false ⟨P, hP, hne⟩).elim⟩
  · have hf_inj :
        Function.Injective (fun P : Perf ↦
            (⟨P.val, P.property.1.isClosed⟩ : {F : Set X | IsClosed F})) :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun s : {F : Set X | IsClosed F} ↦ s.val) h)
    have hcard : #Perf ≤ #((Cardinal.continuum.{u}).ord.ToType) := by
      rw [Cardinal.mk_toType, Cardinal.card_ord]
      exact (Cardinal.mk_le_of_injective hf_inj).trans (card_isClosed_le_continuum X)
    obtain ⟨g⟩ := (Cardinal.le_def Perf (Cardinal.continuum.{u}).ord.ToType).mp hcard
    let P : (Cardinal.continuum.{u}).ord.ToType → Perf := Function.invFun g
    have hP_surj : Function.Surjective P := Function.invFun_surjective g.injective
    let step (i : (Cardinal.continuum.{u}).ord.ToType)
        (prev : ∀ j : (Cardinal.continuum.{u}).ord.ToType, j < i → X × X) : X × X :=
      (exists_pair_sdiff_bernsteinAvoidSet (P i).property.1 (P i).property.2
        (fun j : {j // j < i} ↦ prev j.val j.property)).choose
    let seq : (Cardinal.continuum.{u}).ord.ToType → X × X := WellFounded.fix wellFounded_lt step
    have hspec (i : (Cardinal.continuum.{u}).ord.ToType) :
        (seq i).1 ∈ (P i).val \ bernsteinAvoidSet (fun j : {j // j < i} ↦ seq j.val) ∧
          (seq i).2 ∈ (P i).val \ bernsteinAvoidSet (fun j : {j // j < i} ↦ seq j.val) ∧
          (seq i).2 ≠ (seq i).1 := by
      dsimp only [seq]
      rw [WellFounded.fix_eq wellFounded_lt step i]
      exact (exists_pair_sdiff_bernsteinAvoidSet (P i).property.1 (P i).property.2
        (fun j : {j // j < i} ↦ seq j.val)).choose_spec
    refine ⟨range (fun i ↦ (seq i).1), fun Q hQ hne ↦ ?_⟩
    obtain ⟨i, hi⟩ := hP_surj ⟨Q, hQ, hne⟩
    have hQi : (P i).val = Q := congrArg Subtype.val hi
    refine ⟨⟨(seq i).1, hQi ▸ (hspec i).1.1, ⟨i, rfl⟩⟩,
      ⟨(seq i).2, hQi ▸ (hspec i).2.1.1, ?_⟩⟩
    rintro ⟨j, hj_eq⟩
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact (hspec i).2.1.2 (Or.inl ⟨⟨j, hlt⟩, hj_eq⟩)
    · exact (hspec j).2.2 hj_eq.symm
    · exact (hspec j).1.2 (Or.inr ⟨⟨i, hgt⟩, hj_eq.symm⟩)

/-- Non-vacuity witness for `IsTotallyImperfect` on a nontrivial topological space. -/
lemma exists_nontrivial_isTotallyImperfect :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Set X), IsTotallyImperfect A :=
  ⟨ℝ, inferInstance, inferInstance, bernsteinSetReal,
    isBernsteinSet_bernsteinSetReal.isTotallyImperfect⟩

/-- Non-tautology witness for `IsTotallyImperfect` on a nontrivial topological space. -/
lemma exists_nontrivial_not_isTotallyImperfect :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Set X), ¬ IsTotallyImperfect A :=
  ⟨ℝ, inferInstance, inferInstance, univ, not_isTotallyImperfect_univ⟩

end OxtobyAndExistence

end Descriptive
